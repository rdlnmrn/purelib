module

public import Purelib.Data.CCL.Name.Boxed.Basic
public import Purelib.Data.CCL.Encoding.Prefix.Cursor
public import Purelib.Geometry.Projective.Chordal.Enclosure.Box
public import Purelib.Geometry.Projective.Chordal.Box.Interior
public import Purelib.Geometry.Projective.Chordal.Transport
import Purelib.Geometry.Projective.Chordal.DyadicTail
import Purelib.Geometry.Projective.Line.Matrix.Gaussian
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Chordal.Equivalence
import Purelib.Geometry.Projective.Chordal.Triangle
import Purelib.Geometry.Projective.Homography.Semantics
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Replicate
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Whole affine boxes for canonical raw prefixes ending in a loop-unary run. -/

public section
namespace Purelib.Data.CCL.Name.Boxed.Loop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.CCL.Encoding
open Encoding.Parser.Semantics.Prefix (Represented)
open Encoding.Prefix (Cursor)
open Purelib.Geometry.Projective
open Line (Proj)
open Line.Matrix.Gaussian.Mat2 (act_hasNonzeroCoordinate)
open Chordal.Box.Interior (strictChordalGap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The squared chordal diameter paid by the saved decoder and the unfinished unary counter. -/
@[expose] def diameter (s : Parser.State) (count : Nat) : Rational :=
  4 * (Chordal.Transport.terminalCoefficient s.matrix / (1 + (2 : Rational) ^ count))

private theorem toTruncation (s : Parser.State) {count : Nat} (phase : s.phase = .loopUnary count)
    (det : Matrix2.Matrix2.determinant s.matrix ≠ 0) {input tail : Canonical}
    (rep : Parser.Semantics.State.Represents s input tail) :
    Chordal.Basic.chordalSq (Proj.affine input) s.truncation ≤
      Chordal.Transport.terminalCoefficient s.matrix / (1 + (2 : Rational) ^ count) := by
  have large := rep.2.2.2
  rw [phase] at large
  change (2 : Rational) ^ count < tail.normSq at large
  let t : Chordal.DyadicTail.LoopTail count := .affine tail
    (large.trans_eq (Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical tail).symm)
  have transport := Chordal.DyadicTail.chordalSq_act_loopTail_le s.matrix det t
  have eq := Homography.Semantics.actAffine_equivalent_homographic s.matrix tail input rep.1 rep.2.1.symm
  exact (Chordal.Equivalence.chordalSq_eq_of_equivalent_left
    (act_hasNonzeroCoordinate det (Line.Gaussian.Proj.affine_hasNonzeroCoordinate tail))
    (Line.Gaussian.Proj.affine_hasNonzeroCoordinate input) eq s.truncation).symm.trans_le transport

/-- Every pair of affine inputs represented by the same unfinished loop lies within its squared chordal diameter. -/
theorem distance (s : Cursor) (valid : s.Valid) {count : Nat} (phase : s.state.phase = .loopUnary count)
    {other : Canonical} (represented : Represented s.word other) :
    Chordal.Basic.chordalSq (Proj.affine s.point) (Proj.affine other) ≤ diameter s.state count := by
  obtain ⟨tail, rep⟩ := represented
  rw [← valid.stateSpec] at rep
  have left := toTruncation s.state phase valid.determinant valid.represents
  have right := toTruncation s.state phase valid.determinant rep
  rw [Chordal.Basic.chordalSq_comm] at right
  have middle := act_hasNonzeroCoordinate valid.determinant Line.Gaussian.Proj.omega_hasNonzeroCoordinate
  exact (Chordal.Triangle.chordalSq_triangle_two (Line.Gaussian.Proj.affine_hasNonzeroCoordinate s.point) middle
    (Line.Gaussian.Proj.affine_hasNonzeroCoordinate other)).trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct left right) (by decide : (0 : Rational) ≤ 2)).trans_eq (by unfold diameter; ring1))

private theorem nonzero (s : Cursor) (valid : s.Valid) {count : Nat} (phase : s.state.phase = .loopUnary count) :
    s.point ≠ 0 := by
  intro zero
  have represented := s.represented valid
  rw [zero] at represented
  rw [valid.stateSpec] at phase
  cases wordEq : s.word with
  | nil => rw [wordEq] at phase; cases phase
  | cons bit rest =>
    rw [wordEq] at represented phase
    let low := false :: List.replicate rest.length true
    have length : (bit :: rest).length = low.length := by
      change rest.length + 1 = (List.replicate rest.length true).length + 1
      exact congrArg (· + 1) (Purelib.Data.List.Replicate.length_replicate ..).symm
    have shared := Parser.Semantics.Prefix.represented_prefix_of_length_le length.le represented
      (Parser.Semantics.Prefix.represented_zero_low _)
    rw [shared.eq_of_length length] at phase
    change (Parser.State.parse (false :: List.replicate rest.length true)).phase = _ at phase
    rw [Parser.State.parse_lowUnary] at phase
    cases phase

/-- The original unary cylinder as a chordal enclosure of its represented affine readings. -/
@[expose] def enclosure (s : Cursor) (valid : s.Valid) {count : Nat} (phase : s.state.phase = .loopUnary count) :
    Chordal.Enclosure (fun p => ∃ z, Represented s.word z ∧ p = Proj.affine z) where
  center := Proj.affine s.point
  radiusSq := diameter s.state count
  centerValid := Line.Gaussian.Proj.affine_hasNonzeroCoordinate _
  nonnegative := (Chordal.Basic.chordalSq_nonneg _ _).trans (distance s valid phase (s.represented valid))
  valid := fun ⟨_, _, same⟩ => same ▸ Line.Gaussian.Proj.affine_hasNonzeroCoordinate _
  near := fun ⟨_, represented, same⟩ => same ▸ distance s valid phase represented

/-- The observed parser phase or unpaid boundary gap of a finite loop-cylinder request. -/
inductive Debt (s : Cursor) (box : Purelib.Geometry.Rational.Box) where
  /-- The saved parser is in a different phase. -/
  | otherPhase (observed : ∀ n, s.state.phase ≠ .loopUnary n)
  /-- The actual unary count has not paid the target's strict boundary gap. -/
  | unresolved (count : Nat) (phase : s.state.phase = .loopUnary count)
      (unpaid : strictChordalGap box s.point ≤ diameter s.state count)
      (valid : s.Valid) (observation : Chordal.Enclosure.BoxObstruction (enclosure s valid phase) box)

attribute [local irreducible] enclosure diameter strictChordalGap in
constructive_injectivity Debt

private def checkCoordinates (s : Cursor) (valid : s.Valid) {count : Nat} (phase : s.state.phase = .loopUnary count)
    (box : Purelib.Geometry.Rational.Box) (unpaid : strictChordalGap box s.point ≤ diameter s.state count) :
    Except (Debt s box) (Cover s.word box) :=
  match (enclosure s valid phase).readBox box with
  | .ok bounds => .ok ⟨s.point, nonzero s valid phase, s.represented valid, fun {z} represented => by
      have inside := (bounds.down (p := Proj.affine z) ⟨z, represented, rfl⟩).2
      rw [Line.Gaussian.Proj.affineReading_affine] at inside
      exact inside.contains⟩
  | .error why => .error (.unresolved count phase unpaid valid why)

/-- Test the entire saved word against a box using its retained matrix, phase and affine sample. -/
def check (s : Cursor) (valid : s.Valid) (box : Purelib.Geometry.Rational.Box) (inside : box.StrictContains s.point) :
    Except (Debt s box) (Cover s.word box) :=
  match phase : s.state.phase with
  | .loopUnary count =>
    if paid : diameter s.state count < strictChordalGap box s.point then
      .ok ⟨s.point, nonzero s valid phase, s.represented valid, fun represented =>
        Chordal.Box.Interior.contains_of_chordalSq_lt_boundaryGap inside
          ((distance s valid phase represented).trans_lt paid)⟩
    else checkCoordinates s valid phase box (le_of_not_gt paid)
  | .initial | .highUnary _ | .lowUnary _ | .sector .. => .error (.otherPhase (by intro n h; rw [phase] at h; cases h))

end Purelib.Data.CCL.Name.Boxed.Loop
