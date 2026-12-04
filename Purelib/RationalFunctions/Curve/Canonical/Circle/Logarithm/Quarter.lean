module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Anchored

/-!
# Complete source primitive paths on original circle quarters

Three guarded original Cayley charts cover the original quarter parameter
interval. Their actual source programs and successive anchored outputs form
one original primitive path. The dependent pair retains its final chart
and that same computed path; it introduces no alternate primitive owner.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitivePath)

/-- Compute a complete original circle quarter's three source cells and retain its final anchored chart and actual path.

The cuts are the actual circle parameters zero, one-third, two-thirds and
one. Their relative Cayley increments are one-third, three-elevenths and
one-fifth, all inside the original reduced disk. Each coordinate and
anchored target is computed once; each stage family supplies its own
retained polynomial pullback and integral program.
-/
@[expose] def quarter (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) :
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 1))) ×
      PrimitivePath source.output terminal.output :=
  let first := reanchorAt base baseNonzero 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide) source
  let middle := reanchorAt base baseNonzero (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide) first
  let terminal := reanchorAt base baseNonzero (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide) middle
  let firstCoordinate := Spatial.Coordinate.build 0
    (Reconstruction.exactReducedValue ((circle base).point (1 / 3)) first.chart)
  let middleCoordinate := Spatial.Coordinate.build 0
    (Reconstruction.exactReducedValue ((circle base).point (2 / 3)) middle.chart)
  let terminalCoordinate := Spatial.Coordinate.build 0
    (Reconstruction.exactReducedValue ((circle base).point 1) terminal.chart)
  let firstStages := fun depth => Local.Primitive.Stage.build firstCoordinate depth
  let middleStages := fun depth => Local.Primitive.Stage.build middleCoordinate depth
  let terminalStages := fun depth => Local.Primitive.Stage.build terminalCoordinate depth
  let firstEdge := edgeAt base baseNonzero 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide)
    source first rfl firstStages
  let middleEdge := edgeAt base baseNonzero (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide)
    first middle rfl middleStages
  let terminalEdge := edgeAt base baseNonzero (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide)
    middle terminal rfl terminalStages
  ⟨terminal, .cons firstEdge (.cons middleEdge (.cons terminalEdge (.nil terminal.output)))⟩

/-- The computed original quarter retains exactly its three original source programs. -/
theorem quarter_programs_length (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) :
    (quarter base baseNonzero source).2.programs.length = 3 := rfl

/-- Each original retained quarter program has its same actual single source cell at every supplied stage.

The witness is the original stage's stored pullback model. This readback
does not construct another cell, stage family or quarter program.
-/
theorem quarter_model_singletons (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) :
    ∀ program, program ∈ (quarter base baseNonzero source).2.programs →
      ∀ depth, ∃ cell, (program.model depth).cells = [cell] := by
  intro program member depth
  unfold quarter at member
  dsimp only [PrimitivePath.programs] at member
  cases member with
  | head =>
    rewrite [edgeAt_model]
    exact ⟨_, rfl⟩
  | tail _ member =>
    cases member with
    | head =>
      rewrite [edgeAt_model]
      exact ⟨_, rfl⟩
    | tail _ member =>
      cases member with
      | head =>
        rewrite [edgeAt_model]
        exact ⟨_, rfl⟩
      | tail _ absent => cases absent

/-- Read the same three original source-program integrals as their genuine finite Horner increments.

The original coefficient primitive identity supplies every increment.
The circle quotient identities identify the actual retained reduced
endpoints; no value is inferred from a winding or endpoint direction. -/
theorem quarter_samples (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0))) (depth : Nat) :
    (quarter base baseNonzero source).2.programs.map (fun program => (program.model depth).integralSample) =
      [Local.Horner.Sample.sample (⟨0, 1 / 3⟩ : Canonical) depth,
       Local.Horner.Sample.sample (⟨0, 3 / 11⟩ : Canonical) depth,
       Local.Horner.Sample.sample (⟨0, 1 / 5⟩ : Canonical) depth] := by
  unfold quarter
  dsimp only [PrimitivePath.programs]
  simp only [List.map_cons, List.map_nil, -eq_self, -iff_self]
  rw [edgeAt_model, edgeAt_model, edgeAt_model]
  rw [Local.Primitive.Stage.path_integralSample, Local.Primitive.Stage.path_integralSample,
    Local.Primitive.Stage.path_integralSample]
  rw [reanchorAt_reduced, reanchorAt_reduced, reanchorAt_reduced]
  have zero : Local.Horner.Sample.sample (0 : Canonical) depth = 0 := by
    rw [Local.Horner.Sample.sample_eq, Local.Horner.Sample.outputFactor_eq,
      Gaussian.Basic.mul_zero, Gaussian.Basic.zero_mul]
  rw [zero, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero]

/-- All three retained original quarter programs admit the supplied circle differential throughout their actual cells.

The ordered chart windows are the exact relative parameters used by the
original constructor. Every stage uses the same stored cell coefficients,
original restoring domain and retained weighted allowance.
-/
theorem quarter_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : RationalCurve.Differential (circle base)) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      (quarter base baseNonzero source).2.programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] := by
  unfold quarter
  dsimp only [PrimitivePath.programs]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
  all_goals
    apply admission_of_stages (fun depth => Local.Primitive.Stage.build _ depth) _
      (fun depth => edgeAt_model _ _ _ _ _ _ _ _ _ _ _ _ depth) base baseNonzero differential
    · exact reanchorAt_reduced _ _ _ _ _ _ _ _ _
    · intro parameter _ upper
      apply (Parameter.restore_denominator_pos (by decide) (by decide) ?_).ne'
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct upper (by decide)).trans (by decide)
    · rw [reanchorAt_reduced]
      decide

/-- The three original source windows cover every point of the complete quarter parameter interval.

The witness is a unit source-cell parameter for one of the same ordered
windows used by the original quarter constructor. Its actual restoring map
is defined and reads the supplied original target parameter exactly.
-/
theorem quarter_covers (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ∃ window : Rational × Rational, window ∈ [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
      ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
        (Parameter.restore window.1).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * window.2)) ∧
        (Parameter.restore window.1).eval (Gaussian.Cast.Path.ofCoordinate (parameter * window.2)) =
          Gaussian.Cast.Path.ofCoordinate time := by
  by_cases first : time ≤ 1 / 3
  · obtain ⟨parameter, insideLower, insideUpper, domain, reading⟩ :=
      Parameter.restore_unit_covers (by decide) (show (0 : Rational) < 1 / 3 by decide) lower first
    exact ⟨(0, 1 / 3), .head _, parameter, insideLower, insideUpper, domain, reading⟩
  have afterFirst : 1 / 3 ≤ time := (Basic.le_total (1 / 3) time).resolve_right first
  by_cases second : time ≤ 2 / 3
  · obtain ⟨parameter, insideLower, insideUpper, domain, reading⟩ :=
      Parameter.restore_unit_covers (by decide) (show (1 / 3 : Rational) < 2 / 3 by decide) afterFirst second
    exact ⟨(1 / 3, 3 / 11), .tail _ (.head _), parameter, insideLower, insideUpper, domain, reading⟩
  have afterSecond : 2 / 3 ≤ time := (Basic.le_total (2 / 3) time).resolve_right second
  obtain ⟨parameter, insideLower, insideUpper, domain, reading⟩ :=
    Parameter.restore_unit_covers (by decide) (show (2 / 3 : Rational) < 1 by decide) afterSecond upper
  exact ⟨(2 / 3, 1 / 5), .tail _ (.tail _ (.head _)), parameter, insideLower, insideUpper, domain, reading⟩

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
