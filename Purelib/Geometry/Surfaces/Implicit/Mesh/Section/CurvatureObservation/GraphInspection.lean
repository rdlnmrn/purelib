module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Graph
public import Purelib.Data.Fin.Check

/-! # A graph admission at a retained original radial observation -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample

open Purelib.Data.Fin (divNat Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat} {scale chord : Cell}

set_option genInjectivity false in
/-- The checked graph reference and its signed contribution at one retained original radial tag.

The graph box and derivative cache use the same original equation. The
certificate retains an in-box proof for the unchanged ambient sample.
-/
public structure GraphReference (sample : Sample seed jet quarter extraDepth scale chord)
    (graphBox : Box) (normal : Fin 3) where
  /-- The graph's exact opposing-face and secant certificate. -/
  patch : Graph.Patch equation graphBox normal
  /-- The patch retained exactly the tests computed on this graph box. -/
  tests_eq : patch.tests = Graph.PatchTests.ofEquation equation graphBox normal
  /-- The already observed point belongs to this graph box. -/
  inside : graphBox.Contains sample.crossing.point
  /-- This graph box's original derivative ranges. -/
  ranges : DerivativeRanges equation graphBox
  /-- The graph box's cache of the two original derivative orders. -/
  jet : PolynomialJet ranges
  /-- The graph term with the actual signed frame and radial weights. -/
  value : Rational
  /-- The cached term uses the original graph reference at the actual retained point. -/
  value_eq : value = sample.graphTerm patch jet
  /-- The total allowance in normalized full-turn units. -/
  allowance : Rational
  /-- The original native term and graph term satisfy the retained allowance. -/
  paid : Fraction.abs (sample.term / quarter.fullTurnDenominator - value) ≤ allowance

set_option genInjectivity false in
/-- The graph attempt at one original sample retains the result of each performed test. -/
public inductive GraphInspection (sample : Sample seed jet quarter extraDepth scale chord)
    (graphBox : Box) (normal : Fin 3) where
  /-- A checked graph with signed term and calibration allowance at this tag. -/
  | certified (reference : GraphReference sample graphBox normal)
  /-- An exact failed membership test at an original coordinate of this tag. -/
  | outside (axis : Fin 3) (different : ¬ (graphBox.axis axis).Contains (sample.crossing.point axis))
  /-- The original computed normal secant interval may contain zero. -/
  | unresolvedSecant (tests : Graph.PatchTests equation graphBox normal)
      (original : tests = Graph.PatchTests.ofEquation equation graphBox normal)
      (possible : (tests.secants normal).range.Contains 0)
  /-- One of the original computed signed face enclosures is unresolved. -/
  | unresolvedFaces (tests : Graph.PatchTests equation graphBox normal)
      (original : tests = Graph.PatchTests.ofEquation equation graphBox normal)
      (orientation : StrictSign (tests.secants normal).range)
      (lower : Decidable (Graph.PatchTests.FaceSign orientation false tests.lower.range))
      (upper : Decidable (Graph.PatchTests.FaceSign orientation true tests.upper.range))
      (unpaid : ¬ Graph.PatchTests.FaceSign orientation false tests.lower.range ∨
        ¬ Graph.PatchTests.FaceSign orientation true tests.upper.range)

/-- Check one proposed graph box and compare it to the unchanged original radial sample. -/
public def inspectGraph (sample : Sample seed jet quarter extraDepth scale chord) (graphBox : Box)
    (normal : Fin 3) :
    GraphInspection sample graphBox normal :=
  match Check.check (fun axis => (graphBox.axis axis).Contains (sample.crossing.point axis)) with
  | .invalid axis different => .outside axis different
  | .valid inside =>
    let tests := Graph.PatchTests.ofEquation equation graphBox normal
    match tests.verify with
    | .unresolvedSecant possible => .unresolvedSecant tests rfl possible
    | .unresolvedFaces orientation lower upper unpaid => .unresolvedFaces tests rfl orientation lower upper unpaid
    | .certified patch same =>
      let ranges := DerivativeRanges.ofEquation equation graphBox
      let jet := PolynomialJet.ofRanges ranges
      let term := sample.graphTerm patch jet
      let fee := sample.graphAllowance patch jet inside
      .certified ⟨patch, same, inside, ranges, jet, term, rfl, fee.val, fee.property⟩

namespace GraphInspection

/-- The original inspection reached a checked graph comparison. -/
@[expose] public def Accepted {sample : Sample seed jet quarter extraDepth scale chord}
    {graphBox : Box} {normal : Fin 3} : GraphInspection sample graphBox normal → Prop
  | .certified _ => True
  | .outside _ _ => False
  | .unresolvedSecant _ _ _ => False
  | .unresolvedFaces _ _ _ _ _ _ => False

/-- Inspect the original outcome constructor when checking finite graph coverage. -/
public instance {sample : Sample seed jet quarter extraDepth scale chord} {graphBox : Box} {normal : Fin 3}
    (observed : GraphInspection sample graphBox normal) : Decidable observed.Accepted := by
  cases observed <;> unfold Accepted <;> infer_instance

/-- Read the retained original graph comparison of a certified attempt. -/
public def reference {sample : Sample seed jet quarter extraDepth scale chord} {graphBox : Box} {normal : Fin 3}
    (observed : GraphInspection sample graphBox normal) (accepted : observed.Accepted) :
    GraphReference sample graphBox normal := by
  cases observed
  · assumption
  all_goals exact False.elim accepted

end GraphInspection

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample
