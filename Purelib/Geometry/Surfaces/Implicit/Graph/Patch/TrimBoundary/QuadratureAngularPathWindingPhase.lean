module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathPhase
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWindingPeriod
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation
-- Read the original paid rows and the original node and scan recursions.
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWinding
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPath
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The actual directed phases of an original implicit boundary word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Plane.Turn.Differential
  (chordReading phasedChordReading phasedChordReading_true phasedWordReading phasedWordReading_nil
    phasedWordReading_cons)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {axis : Axis} {forward : Bool}

/-- The rational coordinates of a retained Gaussian frame ray. -/
private def rayPair (ray : Canonical) : Pair Rational 1 := ⟨ray.re, ray.im⟩

/-- Attach a tag phase to the original directed endpoint pair. -/
private def rayPhase (ascending : Bool) (ends : Canonical × Canonical) : AngularPhase :=
  ((rayPair ends.1, rayPair ends.2), ascending)

/-- The endpoint and tag phase of one actual retained affine scan. -/
public def angularScanPhase (row : PortSegment axis forward) (ascending : Bool) : AngularPhase :=
  rayPhase ascending (row.first.val, row.last.val)

/-- Read the exact rational endpoint pair and phase of the retained affine scan. -/
public theorem angularScanPhase_eq (row : PortSegment axis forward) (ascending : Bool) :
    angularScanPhase row ascending = ((⟨row.first.val.re, row.first.val.im⟩,
      ⟨row.last.val.re, row.last.val.im⟩), ascending) := (rfl)

/-- Read the consecutive endpoint pairs of a finite ray word with both endpoints supplied. -/
private def rayRows (first last : Canonical) : List Canonical → List (Canonical × Canonical)
  | [] => [(first, last)]
  | point :: inside => (first, point) :: rayRows point last inside

/-- A final interior ray splits off the last endpoint pair. -/
private theorem rayRows_snoc (first last point : Canonical) :
    ∀ inside, rayRows first last (inside ++ [point]) = rayRows first point inside ++ [(point, last)]
  | [] => rfl
  | head :: tail => congrArg (List.cons (first, head)) (rayRows_snoc head last point tail)

/-- Reverse the consecutive ray pairs, interchanging the two ends of each pair. -/
private theorem rayRows_reverse (first last : Canonical) : ∀ inside,
    rayRows last first inside.reverse = (rayRows first last inside).reverse.map Prod.swap
  | [] => rfl
  | point :: tail => by
    change rayRows last first (point :: tail).reverse =
      ((first, point) :: rayRows point last tail).reverse.map Prod.swap
    rw [Reverse.reverse_cons, rayRows_snoc, rayRows_reverse point last tail, Reverse.reverse_cons, Map.map_append]
    rfl

/-- The actual port scans read the consecutive phases of their original endpoint word. -/
private theorem phases_portWord (ascending : Bool) (first last : PortRay axis forward) :
    ∀ inside, (portWordSegments first last inside).map (fun row => angularScanPhase row ascending) =
      (rayRows first.val last.val (inside.map Subtype.val)).map (rayPhase ascending)
  | [] => by
    change [(angularScanPhase (PortSegment.between first last) ascending)] =
      [rayPhase ascending (first.val, last.val)]
    rw [angularScanPhase, PortSegment.between_first, PortSegment.between_last]
  | point :: tail => by
    change angularScanPhase (PortSegment.between first point) ascending ::
      (portWordSegments point last tail).map (fun row => angularScanPhase row ascending) =
        rayPhase ascending (first.val, point.val) ::
          (rayRows point.val last.val (tail.map Subtype.val)).map (rayPhase ascending)
    rw [angularScanPhase, PortSegment.between_first, PortSegment.between_last,
      phases_portWord ascending point last tail]

namespace AngularPath

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {finish : Rational} {last : AngularNode direction request solve finish}
variable {grid : Quadrature} {cells : List ClockCell} {reading : Reading direction request solve cells}
variable {first : AngularNode direction request solve (firstClockOf finish cells)}

/-- Read the directed endpoint pairs while visiting the original increasing clock cells. -/
private def physicalRows (path : AngularPath last grid reading first) (ascending : Bool) :
    List (Canonical × Canonical) :=
  match cells with
  | [] => []
  | _ :: _ => rayRows (first.directedRay ascending) (last.directedRay ascending)
      ((path.beforeLastRays ascending).tail.map Prod.snd)

/-- The ambient orientation fixes every paid row's ordering and its retained tag phase. -/
private theorem phases_physical (path : AngularPath last grid reading first)
    {chord allowance : Rational} (read : path.chordValues = some (chord, allowance)) :
    let positive := Orientation.positive patch.orientation
    let ascending := Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed
    path.phases positive = some ((physicalRows path ascending).map
      (fun ends => rayPhase ascending (if ascending then ends else ends.swap))) := by
  dsimp only
  induction path generalizing chord allowance with
  | done => rfl
  | @next cell tail inside sample rest node same after shared comparison later ih =>
    cases comparison with
    | reversed _ =>
      change none = some (chord, allowance) at read
      exact Bool.noConfusion (congrArg Option.isSome read)
    | wide _ _ _ _ _ =>
      change none = some (chord, allowance) at read
      exact Bool.noConfusion (congrArg Option.isSome read)
    | paid saved =>
      let positive := Orientation.positive patch.orientation
      let ascending := Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed
      let phase := fun ends : Canonical × Canonical => rayPhase ascending (if ascending then ends else ends.swap)
      change (later.chordValues.map (fun total => (saved.chord + total.1, saved.allowance + total.2))) =
        some (chord, allowance) at read
      cases tailRead : later.chordValues with
      | none =>
        rw [tailRead] at read
        exact Bool.noConfusion (congrArg Option.isSome read)
      | some total =>
        have tailPhases : later.phases positive = some ((physicalRows later ascending).map phase) :=
          ih tailRead
        have headPhase : saved.phase positive = phase (node.directedRay ascending, after.directedRay ascending) := by
          unfold Sample.AngularChord.phase
          rw [direction.clockSlice_forward, saved.endpoints.first_eq.trans node.frame_eq.symm,
            saved.endpoints.last_eq.trans (congrArg Prod.fst after.frame_eq).symm]
          dsimp only
          have order : (if positive then Differential.boundaryForward firstClock direction.signed
              else !(Differential.boundaryForward firstClock direction.signed)) = ascending :=
            (Orientation.clockAscending_eq_boundaryForward patch firstClock direction.signed).symm
          rw [order]
          unfold phase AngularNode.directedRay rayPhase rayPair
          cases ascending <;> rfl
        have exactRows : physicalRows (.next node same shared (.paid saved) later) ascending =
            (node.directedRay ascending, after.directedRay ascending) :: physicalRows later ascending := by
          cases later <;> rfl
        change (later.phases positive).map (saved.phase positive :: ·) =
          some ((physicalRows (.next node same shared (.paid saved) later) ascending).map phase)
        rw [tailPhases, headPhase, exactRows]
        rfl

variable {path : AngularPath last grid reading first}

/-- A paid angular path uses the exact directed endpoints of each retained interior scan.

The ambient normal controls the orientation sign. An increasing original
clock uses the directed left tags. A decreasing original clock reverses
the row order and retains the phase of its physical tags on each row.
-/
public theorem FrameWord.directedPhases_eq
    (word : path.FrameWord axis forward
      (Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed))
    {chord allowance : Rational} (read : path.chordValues = some (chord, allowance)) :
    path.directedPhases (Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed)
      (Orientation.positive patch.orientation) =
      some (word.scans.map fun row => angularScanPhase row
        (Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed)) := by
  unfold directedPhases
  rw [phases_physical path read]
  generalize order : Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed = ascending at *
  cases cells with
  | nil =>
    rw [word.scans_empty rfl]
    cases ascending <;> rfl
  | cons head tail =>
    rw [word.scans_nonempty (by intro empty; cases empty), phases_portWord,
      word.source_eq, word.target_eq, word.inside_eq]
    cases ascending
    · change some (((rayRows (first.directedRay false) (last.directedRay false)
          ((path.beforeLastRays false).tail.map Prod.snd)).map (fun ends => rayPhase false ends.swap)).reverse) =
        some ((rayRows (last.directedRay false) (first.directedRay false)
          ((path.beforeLastRays false).tail.reverse.map Prod.snd)).map (rayPhase false))
      rw [Reverse.map_reverse, rayRows_reverse, Map.map_map, Reverse.map_reverse]
      rfl
    · rfl

/-- Keep both actual wall attachments and the original phases of all internal rows. -/
public def FrameWord.attachedPhases {ascending : Bool} (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) : List AngularPhase :=
  angularScanPhase (PortSegment.between entry word.source) true ::
    (word.scans.map (fun row => angularScanPhase row ascending) ++
      [angularScanPhase (PortSegment.between word.target exit) true])

/-- The phased inventory adds only the two actual directed-left wall connectors. -/
public theorem FrameWord.attachedPhases_eq {ascending : Bool} (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) :
    word.attachedPhases entry exit = angularScanPhase (PortSegment.between entry word.source) true ::
      (word.scans.map (fun row => angularScanPhase row ascending) ++
        [angularScanPhase (PortSegment.between word.target exit) true]) := (rfl)

/-- Appending an original affine phase appends its exact tagged contribution. -/
private theorem phaseReading_snoc (clock : Quadrature) (last : AngularPhase) : ∀ rows : List AngularPhase,
    phasedWordReading (rows ++ [last]) Prod.fst Prod.snd clock =
      phasedWordReading rows Prod.fst Prod.snd clock + phasedChordReading last.1.1 last.1.2 last.2 clock
  | [] => by
    change phasedWordReading [last] Prod.fst Prod.snd clock = _
    rw [phasedWordReading_cons, phasedWordReading_nil]
    ring1
  | head :: tail => by
    change phasedWordReading (head :: (tail ++ [last])) Prod.fst Prod.snd clock = _
    rw [phasedWordReading_cons, phasedWordReading_cons, phaseReading_snoc clock last tail]
    ring1

/-- The attached phase reading differs by exactly the two genuine directed-left wall chords. -/
public theorem FrameWord.attachedPhases_read {ascending : Bool} (word : path.FrameWord axis forward ascending)
    (entry exit : PortRay axis forward) (clock : Quadrature) :
    phasedWordReading (word.attachedPhases entry exit) Prod.fst Prod.snd clock =
      phasedWordReading (word.scans.map fun row => angularScanPhase row ascending) Prod.fst Prod.snd clock +
        (chordReading ⟨entry.val.re, entry.val.im⟩ ⟨word.source.val.re, word.source.val.im⟩ clock +
          chordReading ⟨word.target.val.re, word.target.val.im⟩ ⟨exit.val.re, exit.val.im⟩ clock) := by
  rw [word.attachedPhases_eq, phasedWordReading_cons, phaseReading_snoc, angularScanPhase_eq, angularScanPhase_eq,
    PortSegment.between_first, PortSegment.between_last, PortSegment.between_first, PortSegment.between_last]
  dsimp
  rw [phasedChordReading_true, phasedChordReading_true]
  ring1

/-- Compare the attached original affine word to the ambient-oriented original sampled angular term.

The angular path keeps its previously paid approximation at the same
chord clock. The two exact wall chords pay their retained endpoint fee
in the original quarter-period normalization.
-/
public theorem FrameWord.attachedPhases_gap_le
    (word : path.FrameWord axis forward
      (Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed))
    (entry exit : PortRay axis forward) {terms : TurningTerms} (observed : reading.totals = some terms)
    {chord allowance : Rational} (read : path.chordValues = some (chord, allowance)) :
    let scale := request.period.read 1 / request.period.fullTurnDenominator
    Fraction.abs (scale * phasedWordReading (word.attachedPhases entry exit) Prod.fst Prod.snd grid -
      Differential.directed (Orientation.positive patch.orientation) terms.angular) ≤
      allowance + scale * word.attachmentFee entry exit := by
  dsimp only
  let scale := request.period.read 1 / request.period.fullTurnDenominator
  let positive := Orientation.positive patch.orientation
  let ascending := Orientation.clockAscending patch (solvingAxis normal firstClock) direction.signed
  let center := phasedWordReading (word.scans.map fun row => angularScanPhase row ascending) Prod.fst Prod.snd grid
  let attached := phasedWordReading (word.attachedPhases entry exit) Prod.fst Prod.snd grid
  let ends := chordReading ⟨entry.val.re, entry.val.im⟩ ⟨word.source.val.re, word.source.val.im⟩ grid +
    chordReading ⟨word.target.val.re, word.target.val.im⟩ ⟨exit.val.re, exit.val.im⟩ grid
  have central := path.chordValues_eq_directedPhases ascending positive
  rw [read, word.directedPhases_eq read] at central
  have original : Differential.directed positive chord = scale * center := Option.some.inj central
  have endpoint : attached = center + ends := word.attachedPhases_read entry exit grid
  have scaleNonnegative : 0 ≤ scale := (Field.div_pos_direct
    ((by decide +kernel : (0 : Rational) < 1).trans_le request.period.one_le_read_one)
    ((by decide +kernel : (0 : Rational) < 4).trans_le request.period.four_le_fullTurnDenominator)).le
  have middle : Fraction.abs (Differential.directed positive chord -
      Differential.directed positive terms.angular) ≤ allowance := by
    have base := path.gap_le observed read
    unfold Differential.directed
    cases positive
    · change Fraction.abs (-chord - -terms.angular) ≤ allowance
      have opposed : -chord - -terms.angular = -(chord - terms.angular) := by ring1
      rw [opposed, Bounds.Abs.abs_neg_direct]
      exact base
    · exact base
  have terminal : Fraction.abs (scale * ends) ≤ scale * word.attachmentFee entry exit := by
    rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative scaleNonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (word.attachmentTerms_abs_le entry exit grid) scaleNonnegative
  change Fraction.abs (scale * attached - Differential.directed positive terms.angular) ≤ _
  rw [endpoint]
  have combined : scale * (center + ends) - Differential.directed positive terms.angular =
      (Differential.directed positive chord - Differential.directed positive terms.angular) + scale * ends := by
    rw [original]
    ring1
  rw [combined]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct middle terminal)

end AngularPath

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading
