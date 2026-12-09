module

public import Purelib.Data.CCL.Encoding.Prefix.Cursor
public import Purelib.Geometry.Rational.Box.Interval
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Geometry.CCL.Parser.Formula.Input
public import Purelib.Geometry.Projective.Hermitian.Formula.Box.Inspection
import Purelib.Geometry.Projective.Hermitian.Formula.Box.Override
import Purelib.Data.CCL.Encoding.Parser.Inverse
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.List.Append
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Canonical affine CCL prefixes common to every point of a closed real interval. -/

public section
namespace Purelib.Geometry.CCL.Prefix

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.CCL.Encoding.Prefix (Cursor)
open CCL.Encoding.Parser.Semantics.Prefix (Represented CanStep)
open Rat.Fraction (Rational)
open Purelib.Geometry.Projective
open Purelib.Geometry.Rational.Box.Interval (intervalBox ofCoordinate_mem_intervalBox)
open Projective.Hermitian (Atom)
open Projective.Hermitian.Formula (BoundaryFormula)
open Projective.Hermitian.Formula.Box (Override inspectWith)

/-- A saved canonical parser rooted at the lower endpoint, with its word certified over the entire interval. -/
structure RealInterval (range : Rat.Interval.Bounds) where
  /-- The exact sample, word, parser, inverse chart and local tail. -/
  sample : Cursor
  /-- All caches belong to this word and sample. -/
  valid : sample.Valid
  /-- The sample is the lower endpoint of the current real interval. -/
  point_eq : sample.point = realPoint range.lower
  /-- Each real reading in the current interval has this exact raw prefix. -/
  represented : ∀ {x}, range.Contains x → Represented sample.word (realPoint x)

constructive_injectivity RealInterval

namespace RealInterval

variable {range : Rat.Interval.Bounds}

/-- Retain a word and its decoder caches at a new represented sample, updating just the local tail. -/
private def resample (cursor : Cursor) (valid : cursor.Valid) (point : Canonical)
    (represented : Represented cursor.word point) : {next : Cursor // next.Valid} := by
  let tail := Homography.Basic.homographic cursor.inverseMatrix point
  have same : ∃ t, Purelib.Data.CCL.Encoding.Parser.Semantics.State.Represents cursor.state point t :=
    valid.stateSpec.symm ▸ represented
  have shows := Purelib.Data.CCL.Encoding.Parser.represents_inverse_tail_of_represented cursor.state point
    valid.determinant same
  refine ⟨⟨point, cursor.word, cursor.state, cursor.inverseMatrix, tail⟩,
    valid.stateSpec, valid.determinant, valid.inverseSpec, rfl, ?_⟩
  change CCL.Encoding.Parser.Semantics.State.Represents cursor.state point
    (Homography.Basic.homographic cursor.inverseMatrix point)
  rwa [valid.inverseSpec]

/-- Begin at the empty word and retain the original lower endpoint as the parser sample. -/
def initial (range : Rat.Interval.Bounds) : RealInterval range := by
  let point := realPoint range.lower
  let start : Cursor := ⟨point, [], CCL.Encoding.Parser.State.initialState,
    Cursor.zero.inverseMatrix, point⟩
  have represents := CCL.Encoding.Parser.Semantics.State.initialState_represents point
  have tail := CCL.Encoding.Parser.inverseTail_eq _ point point (CCL.Encoding.Parser.State.parse_det_ne []) represents
  exact ⟨start, ⟨rfl, Cursor.zero_valid.determinant, rfl, tail.symm, represents⟩, rfl,
    fun _ => CCL.Encoding.Parser.Semantics.Prefix.represented_nil _⟩

/-- Narrow the source interval without replaying the earlier parser bits.
The inverse decoder is reused for the refined lower endpoint. -/
def restrict (s : RealInterval range) (next : Rat.Interval.Bounds) (within : next.Refines range) :
    RealInterval next := by
  have keep {x} (inside : next.Contains x) := s.represented ⟨within.1.trans inside.1, inside.2.trans within.2⟩
  let sample := resample s.sample s.valid (realPoint next.lower) (keep ⟨le_rfl, next.valid⟩)
  exact ⟨sample.val, sample.property, rfl, keep⟩

/-- A smaller interval keeps the word, parser state and inverse matrix of the earlier cursor. -/
theorem restrict_caches (s : RealInterval range) (next : Rat.Interval.Bounds) (within : next.Refines range) :
    let sample := (s.restrict next within).sample
    sample.word = s.sample.word ∧ sample.state = s.sample.state ∧ sample.inverseMatrix = s.sample.inverseMatrix :=
  ⟨rfl, rfl, rfl⟩

/-- Forms proportional to the imaginary coordinate vanish on the whole physical interval.
This preserves the canonical weak and strict sector conventions on the real axis. -/
private def axisOverride (range : Rat.Interval.Bounds) (atom : Atom) :
    Option (Override (intervalBox range) (intervalBox range)) :=
  if zero : atom.form.radial = 0 ∧ atom.form.realLinear = 0 ∧ atom.form.constant = 0 then
    some (Override.zero atom (by
      intro value inside
      have imag : value.im = 0 := le_antisymm inside.2.2.2 inside.2.2.1
      unfold Projective.Hermitian.HermitianForm.eval
      rw [zero.1, zero.2.1, zero.2.2, imag]
      ring1))
  else none

/-- The next-bit formula pulled back through the saved inverse matrix. -/
@[expose] def child (s : RealInterval range) (bit : Bool) : BoundaryFormula :=
  (Parser.Formula.incrementalAdvanceFormula s.sample.state bit).pullback s.sample.inverseMatrix

private theorem child_iff (s : RealInterval range) {x : Rational} (inside : range.Contains x) (bit : Bool) :
    (s.child bit).Holds (realPoint x) ↔ CanStep s.sample.state (realPoint x) bit := by
  obtain ⟨tail, represented⟩ := s.represented inside
  have same := Parser.Formula.inputIncrementalAdvanceFormula_canStep_iff s.sample.state (realPoint x)
    tail s.valid.determinant (s.valid.stateSpec.symm ▸ represented) bit
  unfold child
  rw [s.valid.inverseSpec]
  exact same

/-- The terminal sample or unresolved atom that stopped this finite request at its saved prefix. -/
inductive Stop (s : RealInterval range) where
  /-- The lower endpoint is terminal at this word. No further bit is common to the whole interval. -/
  | terminal (noBit : ∀ bit, ¬ CanStep s.sample.state s.sample.point bit)
  /-- The lower endpoint selected a bit, but its sign test did not certify the entire current interval. -/
  | boundary (next : Cursor.Advance s.sample) (atom : Atom) (member : atom ∈ (s.child next.bit).atoms)
      (unpaid : Projective.Hermitian.Box.certificate? atom.form (intervalBox range) (intervalBox range)
        (Purelib.Geometry.Rational.Box.refines_refl _) (realPoint range.lower)
        (ofCoordinate_mem_intervalBox ⟨le_rfl, range.valid⟩) = none)

constructive_injectivity Stop

/-- A common one-bit advance, including the original endpoint parser transition and the extended interval cursor. -/
structure Extension (s : RealInterval range) where
  /-- The exact advance of the retained sample. -/
  step : Cursor.Advance s.sample
  /-- Every input in the same interval represents the advanced sample's word. -/
  uniform : ∀ {x}, range.Contains x → Represented step.next.word (realPoint x)

constructive_injectivity Extension

/-- Continue with the actual parser and inverse chart from the certified one-bit advance. -/
@[expose] def Extension.next {s : RealInterval range} (e : Extension s) : RealInterval range :=
  ⟨e.step.next, e.step.valid, e.step.pointEq.trans s.point_eq, e.uniform⟩

/-- Compute the endpoint's next bit and inspect its pulled-back Hermitian conditions over the whole interval.
A singleton inherits the exact endpoint decision, including a terminal at a completed block. -/
def step (s : RealInterval range) : Except (Stop s) (Extension s) := by
  cases s.sample.nextBit s.valid with
  | terminal noBit => exact .error (.terminal noBit)
  | advanced next =>
    have here : range.Contains range.lower := ⟨le_rfl, range.valid⟩
    have endpoint := next.pointEq.trans s.point_eq
    if fixed : range.lower = range.upper then
      exact .ok ⟨next, fun inside => (le_antisymm (inside.2.trans_eq fixed.symm) inside.1).symm ▸
        (endpoint ▸ next.next.represented next.valid)⟩
    else
      let formula := s.child next.bit
      let overrides := formula.atoms.filterMap (axisOverride range)
      cases inspectWith (intervalBox range) (intervalBox range) overrides formula
          (Purelib.Geometry.Rational.Box.refines_refl _) (realPoint range.lower)
          (ofCoordinate_mem_intervalBox here) with
      | unresolved atom member _ unpaid => exact .error (.boundary next atom member unpaid)
      | stable stable =>
        have selected : CanStep s.sample.state (realPoint range.lower) next.bit :=
          ⟨next.next.tail, next.stateEq ▸ (endpoint ▸ next.valid.represents)⟩
        have holds := (s.child_iff here next.bit).mpr selected
        refine .ok ⟨next, fun inside => ?_⟩
        obtain ⟨tail, possible⟩ := (s.child_iff inside next.bit).mp
          ((stable.holds_iff (ofCoordinate_mem_intervalBox here) (ofCoordinate_mem_intervalBox inside)).mp holds)
        exact ⟨tail, next.valid.stateSpec ▸ (next.stateEq.symm ▸ possible)⟩

/-- A finite common-prefix request retains the precise new suffix and the reason for a short return. -/
structure Result (s : RealInterval range) (count : Nat) where
  /-- The actual last uniformly represented word and its parser caches. -/
  last : RealInterval range
  /-- The newly established bits in emission order. -/
  suffix : List Bool
  /-- The result extends the original word by exactly the returned suffix. -/
  word_eq : last.sample.word = s.sample.word ++ suffix
  /-- The request issues at most the original number of bits. -/
  within : suffix.length ≤ count
  /-- Either every requested bit was established, or a retained parser or boundary obstruction stopped the request. -/
  outcome : Sum (PLift (suffix.length = count)) (Stop last)

constructive_injectivity Result

/-- Inspect at most the requested number of canonical bits, preserving every already admitted bit on an early stop. -/
def request (s : RealInterval range) : (count : Nat) → Result s count
  | 0 => ⟨s, [], (List.Append.append_nil _).symm, Nat.le_refl _, .inl ⟨rfl⟩⟩
  | count + 1 =>
    match s.step with
    | .error why => ⟨s, [], (List.Append.append_nil _).symm, Nat.zero_le _, .inr why⟩
    | .ok advance =>
      let rest := advance.next.request count
      ⟨rest.last, advance.step.bit :: rest.suffix, rest.word_eq.trans
        ((congrArg (· ++ rest.suffix) advance.step.wordEq).trans (List.Append.append_assoc _ _ _)),
        Nat.succ_le_succ rest.within, match rest.outcome with
          | .inl paid => .inl ⟨congrArg Nat.succ paid.down⟩
          | .inr stopped => .inr stopped⟩
termination_by structural count => count

end RealInterval
end Purelib.Geometry.CCL.Prefix
end
