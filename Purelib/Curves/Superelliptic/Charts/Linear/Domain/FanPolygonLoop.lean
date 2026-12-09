module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath.Loop
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ClockProgramJoin
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Path
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Tactic.Ring

/-!
# A closed polygonal path in one original reciprocal fan face

The path starts at the apex, visits the supplied ordered reciprocal
vertices, and closes at the apex. All affine edges are kept. Exact
endpoint clock equalities join the original programs, with a stationary
inner slide only at reciprocal zero.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (Path)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)
open ReciprocalSector (ClockProgram arriveAtApex departFromApex lineClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The already admitted reciprocal square of the same original saved chart. -/
abbrev domain (saved : LinearCharts curve degree) : Box :=
  Box.symmetric (reciprocalDomainRadius saved.radius) (reciprocalDomainRadius_positive saved.radius_positive).le

/-- A raw vertex has exact membership in the chosen original sector and admitted square. -/
abbrev Vertex (saved : LinearCharts curve degree) (side : Fin 4) :=
  {point : Canonical // (domain saved).Contains point ∧ ReciprocalSector side point}

/-- The actual apex is a vertex in the admitted square and every original fan sector. -/
private def apex (saved : LinearCharts curve degree) (side : Fin 4) : Vertex saved side := by
  let radius := reciprocalDomainRadius saved.radius
  have positive : 0 < radius := reciprocalDomainRadius_positive saved.radius_positive
  have below : -radius ≤ 0 :=
    (neg_le_neg_direct positive.le).trans_eq (by ring1)
  exact ⟨0, ⟨below, positive.le, below, positive.le⟩, ReciprocalSector.apex_mem side⟩

/-- The raw source traverses each supplied directed affine edge in order, finishing at zero. -/
def source (first : Canonical) : List Canonical → UnitParameter → Canonical
  | [] => fun time => Affine.line first (0 - first) time.val
  | next :: rest => ClockProgram.joinedSource next
    (fun time => Affine.line first (next - first) time.val) (source next rest)
termination_by structural vertices => vertices

/-- The first physical read of the original path is its supplied beginning. -/
theorem source_zero (first : Canonical) (vertices : List Canonical) :
    source first vertices ⟨0, by decide, by decide⟩ = first := by
  cases vertices with
  | nil => exact Affine.line_zero first _
  | cons next rest =>
    exact (ClockProgram.joinedSource_zero next _ _).trans (Affine.line_zero first _)

/-- The last physical read of the original path is its actual closing apex. -/
theorem source_one (first : Canonical) (vertices : List Canonical) :
    source first vertices ⟨1, by decide, by decide⟩ = 0 := by
  induction vertices generalizing first with
  | nil => exact Affine.line_one first 0
  | cons next rest retained =>
    exact (ClockProgram.joinedSource_one next _ _).trans (retained next)

/-- A raw vertex outside one required closed region prevents admission to this fixed-face program. -/
abbrev Uncovered (saved : LinearCharts curve degree) (side : Fin 4) (vertices : List Canonical) :=
  ∃ point ∈ vertices, ¬ (domain saved).Contains point ∨ ¬ ReciprocalSector side point

/-- Read the same original vertex list with a checked sector and square at every entry. -/
def admitVertices (saved : LinearCharts curve degree) (side : Fin 4) : (vertices : List Canonical) →
    PSum {paid : List (Vertex saved side) // paid.map Subtype.val = vertices} (Uncovered saved side vertices)
  | [] => .inl ⟨[], rfl⟩
  | point :: rest => by
    letI : Decidable (ReciprocalSector side point) := by
      unfold ReciprocalSector Box.Square.Bounds
      infer_instance
    by_cases inside : (domain saved).Contains point
    · by_cases sector : ReciprocalSector side point
      · exact match admitVertices saved side rest with
        | .inl paid => .inl ⟨⟨point, inside, sector⟩ :: paid.val, congrArg (List.cons point) paid.property⟩
        | .inr absent => .inr (by
            obtain ⟨witness, present, failure⟩ := absent
            exact ⟨witness, .tail _ present, failure⟩)
      · exact .inr ⟨point, .head _, .inr sector⟩
    · exact .inr ⟨point, .head _, .inl inside⟩
termination_by structural vertices => vertices

/-- Read one entire original affine edge in its fixed sector, including true zero endpoints. -/
private def edgeProgram (saved : LinearCharts curve degree) (side : Fin 4)
    (first last : Vertex saved side) :
    ClockProgram saved side (fun time => Affine.line first.val (last.val - first.val) time.val) :=
  lineClockPath saved first.val last.val side first.property.1 last.property.1
    (ReciprocalSector.contains_line first.val last.val side first.property.2 last.property.2)

/-- Read all actual edges of the original ordered polygon in their retained fixed face. -/
def clockProgram (saved : LinearCharts curve degree) (side : Fin 4) :
    (first : Vertex saved side) → (vertices : List (Vertex saved side)) →
      ClockProgram saved side (source first.val (vertices.map Subtype.val))
  | first, [] => edgeProgram saved side first (apex saved side)
  | first, next :: rest =>
    (ClockProgram.join saved side next.val (edgeProgram saved side first next)
      (clockProgram saved side next rest) (Affine.line_one _ _) (source_zero next.val _)).val
termination_by structural _ vertices => vertices

/-- The original source is restaged with stationary clocks at the starting and finishing apex. -/
def loopSource (vertices : List Canonical) : UnitParameter → Canonical :=
  ClockProgram.concatenateSource (ClockProgram.concatenateSource (fun _ => 0) (source 0 vertices)) (fun _ => 0)

/-- The closed native cycle retains the complete pointwise original polygonal trajectory. -/
abbrev Loop (saved : LinearCharts curve degree) (side : Fin 4) (vertices : List Canonical) :=
  let base := ApexLink.radialContact side
  {path : ChartPath.NativePath saved base [base] //
    ∀ time : UnitParameter, ((path.step 0).reading time).ordinate = (⟨1, loopSource vertices time⟩ : GaussianLine)}

/-- Prepare the actual closed polygon after verifying every original vertex in its chosen domain. -/
def prepare (saved : LinearCharts curve degree) (side : Fin 4) (vertices : List Canonical) :
    PSum (Loop saved side vertices) (Uncovered saved side vertices) := by
  match admitVertices saved side vertices with
  | .inr absent => exact .inr absent
  | .inl paid =>
    let base := ApexLink.radialContact side
    let zero : UnitParameter := ⟨0, by decide, by decide⟩
    let one : UnitParameter := ⟨1, by decide, by decide⟩
    let original := source 0 vertices
    let native := clockProgram saved side (apex saved side) paid.val
    let originalClock : ClockProgram saved side original :=
      (congrArg (fun points => ClockProgram saved side (source 0 points)) paid.property).mp native
    let departing := departFromApex saved side originalClock (source_zero 0 vertices) zero
    have atFinish : ClockProgram.concatenateSource (fun _ => 0) original one = 0 :=
      (ClockProgram.concatenateSource_one _ _).trans (source_one 0 vertices)
    let arriving := arriveAtApex saved side departing.val atFinish zero
    have starts : arriving.val.1 zero = pairClocks base.1 false base.2 :=
      arriving.property.1.trans departing.property.1
    have finishes : arriving.val.1 one = pairClocks base.1 false base.2 := arriving.property.2
    let piece := ApexPath.prepareFanPiece saved side arriving.val base base false false rfl rfl starts finishes
    exact .inl ⟨Path.cons piece.val (.nil base True.intro), piece.property.2.2⟩

/-- Fill the original signed word of this actual closed polygonal path. -/
def fill (saved : LinearCharts curve degree) {side : Fin 4} {vertices : List Canonical}
    (loop : Loop saved side vertices) : WordRoute saved.face [] (ChartPath.word saved loop.val) :=
  ChartPath.fillClosed saved loop.val ((Path.terminal_eq_getLastD loop.val).trans rfl)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop
