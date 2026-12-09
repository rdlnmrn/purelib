module

import Purelib.Approximation.CCL.Prefix.HalfPlane
import Purelib.Data.CCL.Encoding.Cylinder.Regular
import Purelib.Data.CCL.Encoding.Encoder.Blocks
import Purelib.Data.CCL.Encoding.Prefix.Completion
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.List.BinaryPrefix.Decision
import Purelib.Geometry.Projective.Chordal.Box.Interior
import Purelib.Geometry.Projective.Chordal.Enclosure.Box
import Purelib.Geometry.Projective.Chordal.Enclosure.Infinity
import Purelib.Geometry.Projective.Line.Gaussian

/-! # Exact saved raw prefixes finish through the original sector encoder and their cached decoder chart -/

namespace TestPurelib.Data.CCL.Encoding.Prefix.Completion

open Purelib
open Purelib.Data
open Purelib.Data.CCL
open Purelib.Data.Gaussian
open Purelib.Data.ComplexContinuedFraction.Encoding
open Purelib.Geometry.Rational
open Purelib.Geometry.Projective

/-- Realize a nonzero sample in a proper box and finish its original cursor using the automatically computed bound. -/
private def check (point : Basic.Canonical) (inside : (Box.symmetric 2 (by decide)).Contains point)
    (nonzero : point ≠ 0) : IO Unit := do
  let enclosure := Encoding.Prefix.Enclosure.ofBox (Box.symmetric 2 (by decide)) ⟨by decide, by decide⟩
  let realization := enclosure.realizeSample ⟨point, inside, nonzero⟩
  let original := Encoding.Prefix.Cursor.ofRealization realization
  let finished := original.val.finishEncoding original.property realization.fraction
    realization.numeratorNonzero realization.fractionValue
  let completed := finished.completion
  unless List.BinaryPrefix.Decision.isWordPrefix original.val.word completed.word &&
      List.BinaryPrefix.Decision.isWordPrefix finished.request.next.word completed.word &&
      completed.word.length == finished.request.next.word.length + 1 &&
      decide (completed.encoding.word = [completed.first, completed.second, completed.bit]) &&
      decide (completed.word = finished.encoding.word) &&
      finished.bound == finished.encoding.word.length - original.val.word.length do
    throw (IO.userError "automatic canonical terminal completion lost its original prefix, encoder word or bound")
  unless decide (Line.Gaussian.Proj.affineReading
      (Line.Matrix.act completed.state.matrix Line.Proj.omega) = point) &&
      decide ((Line.Matrix.act completed.state.matrix Line.Proj.omega).q ≠ 0) do
    throw (IO.userError "automatic canonical completion lost its original affine input or projective denominator")
  match finished.request.next.nextBit finished.request.valid with
  | .terminal _ => pure ()
  | .advanced _ => throw (IO.userError "automatic canonical bound failed to reach its actual affine terminal")
  let exactBound := original.val.request original.property (finished.bound - 1)
  let detection := exactBound.next.request exactBound.valid 1
  unless exactBound.suffix.length == finished.bound - 1 &&
      decide (exactBound.next.word = finished.request.next.word) && detection.suffix.isEmpty do
    throw (IO.userError "computed canonical bound lost its exact affine suffix or stop-detection unit")

/-- Compare both orientations and an exact boundary on the same six completed blocks for 355/113. -/
private def checkHalfPlane : IO Unit := do
  let fraction : GaussianInt.Fraction := ⟨⟨355, 0⟩, ⟨113, 0⟩, by decide⟩
  let encoded := Encoding.Encoder.Blocks.encodeBlocks fraction (by decide)
  let read := fun axis => Approximation.CCL.Prefix.readHalfPlane axis encoded.realizes
  match read ⟨1, 0, 1⟩, read ⟨-1, 0, -1⟩, read ⟨0, 1, 0⟩ with
  | .above _, .below _, .unresolved gap budget _ _ _ =>
    unless gap == 0 && budget == 1 / 16 do
      throw (IO.userError "wrong signed gap or squared budget at the real-axis boundary")
  | _, _, _ => throw (IO.userError "incorrect affine half-plane classification for 355/113")

  let disk := Approximation.CCL.Prefix.chordalEnclosure encoded.realizes
  match disk.inspectInfinity (1/2), disk.inspectReciprocalPower 1 (1/2), disk.inspectReciprocalPower 2 (1/2),
      disk.inspectReciprocalPower 5 (1/2),
      disk.inspectInfinity (Chordal.Basic.chordalSq disk.center Line.Proj.omega) with
  | .within _, .beyond _, .beyond _, .unresolved .., .unresolved gap _ _ _ =>
    unless gap == 0 do throw (IO.userError "wrong signed margin at the exact infinity cutoff")
  | _, _, _, _, _ => throw (IO.userError "incorrect infinity decision on the original completed blocks")
  match disk.readInterval 0 1 ⟨0, 1, by decide⟩ with
  | .unresolved endpoint gap budget _ _ _ _ =>
    unless endpoint == 0 && gap == 0 && budget == 1 / 16 do
      throw (IO.userError "wrong endpoint or budget for the undecided imaginary interval")
  | _ => throw (IO.userError "exact interval endpoint was given a strict decision")

/-- The same completed prefix separates a full box, excludes a real interval and identifies an unpaid imaginary edge. -/
private def checkBox : IO Unit := do
  let fraction : GaussianInt.Fraction := ⟨⟨113, 0⟩, ⟨355, 0⟩, by decide⟩
  let encoded := Encoding.Encoder.Blocks.encodeBlocks fraction (by decide)
  let disk := Approximation.CCL.Prefix.chordalEnclosure encoded.realizes
  let wide := Box.symmetric 2 (by decide)
  let right : Box := ⟨3, 4, -2, 2, by decide, by decide⟩
  let boundary : Box := ⟨-2, 2, 0, 2, by decide, by decide⟩
  match disk.readBox wide, disk.readBox right, disk.readBox boundary with
  | .ok _, .error (.real ⟨.below _, _⟩), .error (.imaginary ⟨.unresolved endpoint gap budget .., _⟩) =>
    unless endpoint == 0 && gap == 0 && budget == 4 * disk.radiusSq do
      throw (IO.userError "incorrect imaginary endpoint or squared budget on the real axis")
  | _, _, _ => throw (IO.userError "incorrect box observations for the completed prefix of 113/355")

/-- The four side margins can certify a whole box before its scalar chordal clearance is paid. -/
private def checkBoxMargin : IO Unit := do
  let origin := Line.Proj.affine (0 : Basic.Canonical)
  let valid := Line.Gaussian.Proj.affine_hasNonzeroCoordinate (0 : Basic.Canonical)
  have nonneg : (0 : Rat.Fraction.Rational) ≤ 2 / 5 := by decide +kernel
  have diagonal : Chordal.Basic.chordalSq origin origin = 0 :=
    Chordal.Basic.chordalSq_eq_zero_of_equivalent (Line.Proj.Equivalent.refl origin)
  let disk : Chordal.Enclosure (fun p => p = origin) :=
    ⟨origin, 2 / 5, valid, nonneg, fun same => same ▸ valid,
      by
        intro point same
        subst point
        rw [diagonal]
        exact nonneg⟩
  let box := Box.symmetric 1 (by decide)
  unless decide (Chordal.Box.Interior.strictChordalGap box 0 ≤ disk.radiusSq) do
    throw (IO.userError "expected the scalar clearance to be unpaid for the unit box")
  match disk.readBox box with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "four paid coordinate margins failed to certify the unit box")

/-- Reconstruct one regular block on either side of the terminal-tail distinction. -/
private def checkRegularBlock : IO Unit := do
  let terminal := Encoding.Cylinder.CompletedProjectivePrefixCertificate.ofRegular 5 .southWest
    ⟨-1, -1⟩ (by decide) (by decide)
  let interior := Encoding.Cylinder.CompletedProjectivePrefixCertificate.ofRegular 5 .southWest
    ⟨-(3 / 4), -(3 / 4)⟩ (by decide) (by decide)
  unless decide (Line.Gaussian.Proj.affineReading terminal.val.witness = ⟨0, 8⟩) &&
      decide (Line.Gaussian.Proj.affineReading interior.val.witness = ⟨0, 6⟩) &&
      decide (terminal.val.blocks = interior.val.blocks) do
    throw (IO.userError "regular block changed its terminal or nonterminal imaginary reading")

/-- Check every original sector representative, the radial equality boundary and nonterminal rational examples. -/
public def run : IO Unit := do
  checkRegularBlock
  checkBox
  checkBoxMargin
  checkHalfPlane
  for sector in [Sector.east, Sector.northEast, Sector.north, Sector.northWest,
      Sector.west, Sector.southWest, Sector.south, Sector.southEast] do
    have inside : (Box.symmetric 2 (by decide)).Contains sector.rep := by cases sector <;> decide
    have nonzero : sector.rep ≠ 0 := by cases sector <;> decide
    check sector.rep inside nonzero
  check (⟨3 / 2, 1 / 2⟩ : Basic.Canonical) ⟨by decide, by decide, by decide, by decide⟩ (by decide)
  check (⟨1 / 3, 1 / 2⟩ : Basic.Canonical) ⟨by decide, by decide, by decide, by decide⟩ (by decide)
  IO.print "canonical completion: saved prefixes, all sectors and rational tails finish through original encoder bits\n"

end TestPurelib.Data.CCL.Encoding.Prefix.Completion
