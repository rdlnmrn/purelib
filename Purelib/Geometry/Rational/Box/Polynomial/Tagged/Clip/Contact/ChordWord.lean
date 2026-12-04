module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.Chord
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.TurnDiagonal
public import Purelib.Geometry.Rational.Box.Segment
-- Membership concerns the literal physical parameter read by the same refined port.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.PortsRefinement

/-! # Sew the actual finite original sweep and turn boundary samples -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactWord

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}

/-- One actual directed occurrence of the selected original trim contour. -/
public abbrev Occurrence (model : Sparse Rational 2) (source : Canonical → Rational) (depth : Nat) :=
  Σ cell : ClipCell model source, ContactPiece cell depth

/-- The actual finite representative of an original port, refined from the retained bracket of that port. -/
public def refinedTag (steps : Nat) (exit : Bool) (arc : Occurrence model source depth) : Canonical :=
  (arc.2.port exit).refinedTag steps

/-- The actual checked central root sample of each original sweep or adjacent turn. -/
public def interiorTag (steps : Nat) (arc : Occurrence model source depth) : Canonical :=
  match arc.2 with
  | .sweep axis swept =>
    let time : Rational := 1 / 2
    let bracket := swept.sweepRoot time (by decide +kernel) steps
    fiberPoint axis (swept.sweepClock time) (rootMidpoint bracket.interval)
  | .turn turned => turned.turn.diagonalPoint (rootMidpoint (turned.turn.diagonalBracket steps).interval)

/-- A sampled segment retains its original occurrence and its earlier or later half in original order. -/
public abbrev SampledSegment (model : Sparse Rational 2) (source : Canonical → Rational) (depth : Nat) :=
  Occurrence model source depth × Bool

/-- The first sampled stage begins at the original entry; the second begins at the same actual interior sample. -/
public def segmentStart (steps : Nat) (segment : SampledSegment model source depth) : Canonical :=
  if segment.2 then interiorTag steps segment.1 else refinedTag steps false segment.1

/-- The first sampled stage ends at its actual interior sample; the second ends at the original refined exit. -/
public def segmentFinish (steps : Nat) (segment : SampledSegment model source depth) : Canonical :=
  if segment.2 then refinedTag steps true segment.1 else interiorTag steps segment.1

/-- A refined port sample stays in its actual original leaf. -/
public theorem refinedTag_inside (steps : Nat) (exit : Bool) (arc : Occurrence model source depth) :
    arc.1.sample.box.Contains (refinedTag steps exit arc) := by
  let port := arc.2.port exit
  have within := port.refinedBracket_within steps
  unfold refinedTag ContactPort.refinedTag
  exact arc.2.port_point_inside exit
    ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩

/-- The actual interior sample of either local contour stays in its nominal original leaf. -/
public theorem interiorTag_inside (steps : Nat) (arc : Occurrence model source depth) :
    arc.1.sample.box.Contains (interiorTag steps arc) := by
  cases arc with
  | mk cell piece =>
    cases piece with
    | sweep axis directed =>
      have mid : 0 ≤ (1 / 2 : Rational) ∧ (1 / 2 : Rational) ≤ 1 := by decide +kernel
      have within := directed.sweepRoot_within (1 / 2) mid steps
      exact fiberPoint_mem (directed.sweepClock_inside mid)
        ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
    | turn turned =>
      have within := turned.turn.diagonalBracket_within steps
      exact turned.turn.diagonalPoint_inside
        ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩

/-- Every finite sampled segment stays inside the same original cut leaf. -/
public theorem segment_inside (steps : Nat) (segment : SampledSegment model source depth)
    {ratio : Rational} (unit : 0 ≤ ratio ∧ ratio ≤ 1) :
    segment.1.1.sample.box.Contains
      (Affine.line (segmentStart steps segment) (segmentFinish steps segment - segmentStart steps segment) ratio) := by
  rcases segment with ⟨arc, half⟩
  cases half
  · exact Box.contains_line (refinedTag_inside steps false arc) (interiorTag_inside steps arc) unit
  · exact Box.contains_line (interiorTag_inside steps arc) (refinedTag_inside steps true arc) unit

/-- Replace each original directed occurrence by its two finite actually observed segments, in the same order. -/
@[expose] public def sampledWord : ContactWord model source depth → List (SampledSegment model source depth)
  | [] => []
  | first :: rest => (first, false) :: (first, true) :: sampledWord rest

/-- The sampled boundary retains exactly two labelled finite segments per original directed occurrence. -/
public theorem sampledWord_length (word : ContactWord model source depth) :
    (sampledWord word).length = word.length + word.length := by
  induction word with
  | nil => rfl
  | cons first rest shorter =>
    change (sampledWord rest).length + 1 + 1 = (rest.length + 1) + (rest.length + 1)
    rw [shorter]
    exact (congrArg (· + 1) (Nat.add_right_comm rest.length rest.length 1)).trans
      (Nat.add_assoc (rest.length + 1) rest.length 1)

/-- An actual matched original directed incidence preserves the same finite nonlinear endpoint. -/
public theorem refinedTag_join (steps : Nat) (first last : Occurrence model source depth)
    (same : finish first = start last) :
    refinedTag steps true first = refinedTag steps false last :=
  (first.2.port true).refinedTag_eq_of_key_eq (last.2.port false) (congrArg Prod.fst same) steps

/-- Every shared original side coordinate has the same displaced physical point from either incident leaf.

This uses the existing supported field map on the literal root band.
Different complete side spans therefore preserve all unmatched coarse
intervals and give the same actual overlap point.
-/
public theorem lift_join (steps : Nat) (first last : Occurrence model source depth)
    (same : finish first = start last) (pivot : Rational) :
    (first.2.port true).point ((first.2.port true).lift steps pivot) =
      (last.2.port false).point ((last.2.port false).lift steps pivot) := by
  let left := first.2.port true
  let right := last.2.port false
  have keys : left.key = right.key := congrArg Prod.fst same
  have moved := left.lift_eq_of_key_eq right keys steps pivot
  exact (left.point_eq_of_key_eq right keys (left.lift steps pivot)).trans (congrArg right.point moved)

/-- The original nonempty directed path has a directed sampled path, retaining its literal terminal incidence. -/
private theorem sampled_path (steps : Nat) (first : Occurrence model source depth)
    (rest : ContactWord model source depth)
    {initial terminal : ContactPort.Key × Bool}
    (path : PathEndpoints start finish (first :: rest) initial terminal) :
    ∃ last : Occurrence model source depth, finish last = terminal ∧
      PathEndpoints (segmentStart steps) (segmentFinish steps) (sampledWord (first :: rest))
        (refinedTag steps false first) (refinedTag steps true last) := by
  induction rest generalizing first initial terminal with
  | nil =>
    have atLast : finish first = terminal := path.cons_tail.nil_eq
    exact ⟨first, atLast, .cons (.cons (.nil _))⟩
  | cons next rest tail =>
    have restPath : PathEndpoints start finish (next :: rest) (finish first) terminal := path.cons_tail
    obtain ⟨last, atLast, sampled⟩ := tail next restPath
    have incidence : finish first = start next := restPath.cons_start
    have common := refinedTag_join steps first next incidence
    exact ⟨last, atLast, .cons (.cons (sampled.castStart common.symm))⟩

/-- The same checked original closed word sews the complete two-sample-per-leaf approximation.

Every resulting original endpoint is the finite refinement of the actual
common root bracket. The two-segment word preserves all original sweep
and turn occurrences, including their polarities and exact end order.
-/
public theorem sampled_cycle (steps : Nat) {word : ContactWord model source depth} (nonempty : word ≠ [])
    {anchor : ContactPort.Key × Bool} (path : PathEndpoints start finish word anchor anchor) :
    ∃ root, PathEndpoints (segmentStart steps) (segmentFinish steps) (sampledWord word) root root := by
  cases word with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest =>
    obtain ⟨last, final, sampled⟩ := sampled_path steps first rest path
    have beginning : anchor = start first := path.cons_start
    have closed := refinedTag_join steps last first (final.trans beginning)
    exact ⟨refinedTag steps false first, sampled.castFinish closed⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactWord
