module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryPeriod

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryConnectors

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourcePhysical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Physical

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Jacobian.Boundary
open Jacobian.Boundary.SurfaceReference.Triangle.Physical

/-- The original first physical side retains its true equal east endpoint rays from the actual vertex Jacobians. -/
public theorem first_endpoints : PhysicalSources.Side.endpoints.get 0 =
    ((⟨1, 0⟩ : Canonical), (⟨1, 0⟩ : Canonical)) := by
  rewrite [PhysicalSources.Side.endpoints_original,
    show PhysicalSources.Side.previous 0 = 3 by decide,
    PhysicalSources.Affine.endpoints_original, PhysicalSources.Affine.endpoints_original]
  dsimp only [PhysicalSources.Affine.endpointsAt]
  rewrite [Jacobian.jacobian_value, Jacobian.jacobian_value, source_point, source_point]
  decide

/-- Actual endpoint geometry identifies the first same retained line owner without rebuilding its preparation. -/
private theorem first_line : Line.segment (PhysicalSources.Side.endpoints.get 0).1
    (PhysicalSources.Side.endpoints.get 0).2 = Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 0⟩ :=
  congrArg₂ Line.segment (congrArg Prod.fst first_endpoints) (congrArg Prod.snd first_endpoints)

/-- The original retained differential has zero first-side velocity by its genuine same-endpoint affine line law. -/
private theorem first_tangent (time : Rational) : (PhysicalSources.Side.prepared 0).tangent 1 time = 0 := by
  let actual := (PhysicalSources.Side.prepared 0).cast first_line
  have original := Line.segment_tangent (⟨1, 0⟩ : Canonical) (⟨1, 0⟩ : Canonical) actual.differential time
  have coordinate := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) original
  change actual.tangent 1 time = _ at coordinate
  have retained := CurvePrepared.cast_tangent (PhysicalSources.Side.prepared 0) first_line 1 time
  exact retained.symm.trans (coordinate.trans (by decide))

/-- Actual original first-side differential data proves its true angular source coefficient is zero. -/
private theorem first_coefficient (time : Rational) :
    (PhysicalSources.Side.prepared 0).turningCoefficient 1 time = (0 : Canonical) := by
  rewrite [CurvePrepared.turningCoefficient_unit, first_tangent]
  apply Basic.ext
  · change (_ * 0 - _ * 0) / _ = (0 : Rational)
    exact (congrArg (fun numerator : Rational => numerator /
      ((PhysicalSources.Side.prepared 0).position 1 time).norm) (by ring1)).trans
        (Fraction.Field.zero_div_direct _)
  · rfl

/-- The six physical source programmes are the complete original retained triangle tangent-source bank. -/
private abbrev programs := Perimeter.programs

/-- All six complete physical observations retain their original values, including the three old even occurrences. -/
public abbrev observations := Perimeter.observations

/-- Read each same saved physical source head without a programme or observer factory. -/
@[expose] public def head (index : Fin 6) : CoherentNamed := (observations.get index).output

/-- The original first-side programme genuinely admits zero through its same affine-line differential. -/
private theorem first_admitted : (programs.get 0).Admits (fun _ => (0 : Canonical)) :=
  (PhysicalSources.Side.admitted 0).congr (fun time _ _ => first_coefficient time)

/-- Pay only the missing first physical zero-source factor using its same complete saved Observation. -/
private def firstZero : NamedEquivalent (head 0).name (CoherentNamed.Coherence.exact 0).name :=
  first_admitted.output_equivalent_exact_ofObservation 0 (observations.get 0)

/-- The first physical payment retains its original programme/admission and entire saved observation. -/
private theorem first_zero_original : firstZero =
    first_admitted.output_equivalent_exact_ofObservation 0 (observations.get 0) := by rfl

/-- The original first physical head and coframe head are compared only by their actual paid zero coefficients. -/
private def firstCompared : NamedEquivalent (head 0).name (Source.Boundary.heads 0 1).name :=
  firstZero.trans Source.Boundary.Connectors.stationaryZero.symm

/-- Only the two genuinely varying original frame traces occur in the actual six-entry tangent-source order. -/
@[expose] public def traces : VectorData CoherentNamed 6 :=
  .cons (CoherentNamed.Coherence.exact 0) (.cons (CoherentNamed.Coherence.exact 0)
    (.cons (PhysicalSources.Relative.frameObservations.get 1).output (.cons (CoherentNamed.Coherence.exact 0)
      (.cons DiagonalSources.phaseObservation.output (.cons (CoherentNamed.Coherence.exact 0) .nil)))))

/-- Each source-split type retains the same original physical, actual Trace and coframe terminal heads. -/
private def Split (index : Fin 6) := NamedEquivalent (head index).name
  (CoherentNamed.add (traces.get index) (Source.Boundary.heads index 1)).name

/-- Adopt the genuine North and diagonal source splits, exact corner observations and actual first-side zero payment. -/
private def splits : DependentVector Split :=
  .cons (firstCompared.trans (Add.coherentAdd_zero_left (Source.Boundary.heads 0 1)).symm)
    (.cons (Add.coherentAdd_zero_left (head 1)).symm
      (.cons North.Angular.Source.Physical.split
        (.cons (Add.coherentAdd_zero_left (head 3)).symm
          (.cons DiagonalSources.physical_trace_compared
            (.cons (Add.coherentAdd_zero_left (head 5)).symm .nil)))))

/-- All actual local coefficient payments retain their complete original source/Trace/coframe controller choices. -/
private theorem splits_original : splits =
    .cons (firstCompared.trans (Add.coherentAdd_zero_left (Source.Boundary.heads 0 1)).symm)
      (.cons (Add.coherentAdd_zero_left (head 1)).symm
        (.cons North.Angular.Source.Physical.split
          (.cons (Add.coherentAdd_zero_left (head 3)).symm
            (.cons DiagonalSources.physical_trace_compared
              (.cons (Add.coherentAdd_zero_left (head 5)).symm .nil))))) := by rfl

/-- Both actual varying-Trace source splits remain the same complete already paid controllers. -/
private theorem supplied_original : HEq (splits.get 2) North.Angular.Source.Physical.split ∧
    HEq (splits.get 4) DiagonalSources.physical_trace_compared := ⟨HEq.rfl, HEq.rfl⟩

/-- The original six physical programme owners and all complete observation values remain unchanged. -/
private theorem owners_original : programs = Perimeter.programs ∧ HEq observations Perimeter.observations :=
  ⟨rfl, HEq.rfl⟩


end Coframe.Triangle.Angular.Physical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Physical

open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

/-- Each original Trace slot reads only its actual retained head, including the exact empty corrections. -/
@[expose] public def trace (index : Fin 6) := traces.get index

/-- Each same terminal coframe head remains a selector from its original completed source observation. -/
private def coframe (index : Fin 6) := Source.Boundary.heads index 1

/-- Per-occurrence difference factors retain the exact original physical, Trace and coframe head operands. -/
private def Difference (index : Fin 6) := NamedEquivalent (coframe index).name
  (CoherentNamed.add (head index) (CoherentNamed.neg (trace index))).name

/-- The genuine saved coefficient split derives the same coframe source as physical minus its actual Trace source. -/
private def differenceAt (index : Fin 6) : Difference index := by
  let replace := Congruence.coherentAdd_respects (head index) (CoherentNamed.add (trace index) (coframe index))
    (CoherentNamed.neg (trace index)) (CoherentNamed.neg (trace index)) (splits.get index)
    (NamedEquivalent.refl (CoherentNamed.neg (trace index)).name)
  let first := Add.coherentAdd_assoc (trace index) (coframe index) (CoherentNamed.neg (trace index))
  let middle := coherentAdd_swap_assoc (trace index) (coframe index) (CoherentNamed.neg (trace index))
  let last := Add.coherentAdd_assoc (coframe index) (trace index) (CoherentNamed.neg (trace index))
  let cancelled := (Congruence.coherentAdd_respects (coframe index) (coframe index)
    (CoherentNamed.add (trace index) (CoherentNamed.neg (trace index))) (CoherentNamed.Coherence.exact 0)
    (NamedEquivalent.refl (coframe index).name) (Neg.coherentAdd_neg_right (trace index))).trans
      (Add.coherentAdd_zero_right (coframe index))
  exact (replace.trans (first.trans (middle.trans (last.trans cancelled)))).symm

/-- Retain all six derived difference factors once before the actual supplied-whole-word consumer. -/
private def differences : DependentVector Difference := .ofFn differenceAt

/-- Every retained difference factor keeps its exact original one-pass builder and same saved local split. -/
private theorem difference_original (index : Fin 6) : differences.get index = differenceAt index :=
  DependentVector.ofFn_get _ index

/-- The observed-fold callback adopts the selected completed difference at its three actual supplied head values. -/
private def compareHeads (index : Fin 6) (first last value : CoherentNamed)
    (firstOriginal : first = head index) (lastOriginal : last = trace index)
    (valueOriginal : value = coframe index) :
    NamedEquivalent value.name (CoherentNamed.add first (CoherentNamed.neg last)).name := by
  cases firstOriginal
  cases lastOriginal
  cases valueOriginal
  exact differences.get index

/-- Construct only the missing whole productive physical source word from its six same original observations. -/
@[expose] public def output := Sum.sumList (JacobianTriangle.word.map head)

/-- Construct only the missing ordered whole Trace correction, retaining both original varying source heads. -/
@[expose] public def traceOutput := Sum.sumList (JacobianTriangle.word.map trace)

/-- The physical whole fold retains the actual six original programme occurrences and their complete observations. -/
private theorem output_original : output =
    RefinementProgram.outputSum (JacobianTriangle.word.map fun index => programs.get index) := by
  have rows (word : List (Fin 6)) : Sum.sumList (word.map head) =
      RefinementProgram.outputSum (word.map fun index => programs.get index) := by
    induction word with
    | nil => rfl
    | cons index remaining prior =>
      exact congrArg₂ CoherentNamed.add (observations.get index).output_original prior
  exact rows _

/-- The coframe whole operand is the same already retained terminal-source fold, not a newly computed one. -/
private theorem coframe_output_original : Source.Boundary.Period.output =
    Sum.sumList (JacobianTriangle.word.map coframe) := by rfl

/-- Whole-fold difference adoption consumes the original physical/Trace/coframe folds and saved local factors. -/
private def difference : NamedEquivalent Source.Boundary.Period.output.name
    (CoherentNamed.add output (CoherentNamed.neg traceOutput)).name :=
  Sum.difference_ofObservations head trace coframe compareHeads JacobianTriangle.word
    output traceOutput Source.Boundary.Period.output rfl rfl coframe_output_original

/-- The complete difference constructor preserves its actual original observed heads and three supplied whole folds. -/
private theorem difference_factory : difference =
    Sum.difference_ofObservations head trace coframe compareHeads JacobianTriangle.word
      output traceOutput Source.Boundary.Period.output rfl rfl coframe_output_original := by rfl

/-- The actual physical source word is its genuine retained Trace correction plus the same coframe source word. -/
public def compared : NamedEquivalent output.name
    (CoherentNamed.add traceOutput Source.Boundary.Period.output).name :=
  (Add.coherentAdd_zero_right output).symm.trans
    ((Congruence.coherentAdd_respects output output (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.add (CoherentNamed.neg traceOutput) traceOutput) (NamedEquivalent.refl output.name)
      (Neg.coherentAdd_neg_left traceOutput).symm).trans
        ((Add.coherentAdd_assoc output (CoherentNamed.neg traceOutput) traceOutput).symm.trans
          ((Congruence.coherentAdd_respects (CoherentNamed.add output (CoherentNamed.neg traceOutput))
            Source.Boundary.Period.output traceOutput traceOutput difference.symm
            (NamedEquivalent.refl traceOutput.name)).trans
              (Add.coherentAdd_comm Source.Boundary.Period.output traceOutput))))

/-- The actual physical source-period comparison retains its nonzero Trace word as a complete independent operand. -/
@[expose] public def periodCompared : NamedEquivalent output.name
    (CoherentNamed.add traceOutput Raw.Radial.Canonical.period.1).name :=
  compared.trans (Congruence.coherentAdd_respects traceOutput traceOutput
    Source.Boundary.Period.output Raw.Radial.Canonical.period.1 (NamedEquivalent.refl traceOutput.name)
    Source.Boundary.Period.compared)

/-- The source-period factor retains its genuine observed-word split and original coframe/period payment in order. -/
private theorem period_compared_original : periodCompared =
    compared.trans (Congruence.coherentAdd_respects traceOutput traceOutput
      Source.Boundary.Period.output Raw.Radial.Canonical.period.1 (NamedEquivalent.refl traceOutput.name)
      Source.Boundary.Period.compared) := by rfl


end Coframe.Triangle.Angular.Physical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
