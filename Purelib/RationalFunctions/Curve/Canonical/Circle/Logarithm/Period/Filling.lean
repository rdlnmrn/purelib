module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
public import Purelib.RationalFunctions.Curve.Logarithm.Filling
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Prefix
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Tactic.QuotientFreeOmega

/-!
# Period readings from supplied physical finite fillings

Local source primitives and genuine opposite differential admissions derive
agreement of the two ordered outer words. Their original anchored endpoints
then differ by the actual retained joining source path. Its exact signed
canonical-bank provenance supplies the period reading. The signed integer
is indexed by the two actual independently scanned word lifts, including
every original forward or clockwise prefix occurrence; no exponential selects it.

The constructor consumes a supplied finite filling and source realization.
It does not recognize arbitrary fillings, unequal programs or path words.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.Algebra.FiniteSum.Fin

variable {vertexCount faceCount referenceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
variable {firstPrepared : Turning.Prepared (circle 1) 0 1}
  {secondPrepared : Turning.Prepared (circle Gaussian.Constants.imaginaryUnit) 0 1}
  {thirdPrepared : Turning.Prepared (circle (-1)) 0 1}
  {fourthPrepared : Turning.Prepared (circle (-Gaussian.Constants.imaginaryUnit)) 0 1}

/-- A genuine signed circle prefix and a physical finite filling derive the original anchored period reading.

Both outer words retain actual physical endpoint/adjacency certificates,
original source programs, denominator domains and independent scans. The
reference reverse-polynomial relations and original finite incidence derive
their lifted agreement. The computed correction then reads the actual
signed prefix fold. Finite source FTC, genuine reversed source programs and
local opposite admissions derive its operational period reading. Neither
an outer turn equality, period reading nor proposed integer is an input.
The original canonical endpoint outputs are supplied caches with proof-only
chart provenance; no chart/output factory is used by the adopter.
-/
def transition_of_filling {curves : Fin (slotCount owner) → RationalCurve}
    (preparations : Filling.Preparations curves) (paths : Path.Filling.Paths owner)
    (path_eq : ∀ index, paths index = (preparations.get index).edge)
    (comparisons : Path.Filling.Comparisons paths 1) (defined : Filling.Defined curves)
    (checked : Incidence gluing) (vertices : Fin vertexCount → Pair Rational 1)
    (endpoints : Path.Filling.Endpoints paths vertices) (unit : Path.Filling.UnitParameters paths)
    (oppositePaths : Path.Filling.Opposite paths) (imaginary : Fin faceCount → Bool)
    (certificates : Path.Filling.Certificates checked comparisons imaginary)
    (programs : Triangulation.Programs owner) (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : Triangulation.FacePrimitiveSamples checked programs values)
    (admitted : ∀ slot, (Triangulation.program programs slot).Admits
      (Filling.coefficient preparations slot.code))
    (internalOpposite : ∀ index time, 0 ≤ time → time ≤ 1 →
      Filling.coefficient preparations (Slot.interior index true).code time =
        -Filling.coefficient preparations (Slot.interior index false).code (1 - time))
    (left : List (Slot owner)) {referenceCurves : Fin referenceCount → RationalCurve}
    (referencePreparations : Filling.Preparations referenceCurves)
    (referenceComparisons : DependentVector (fun index => Path.Winding.Comparison
      (referencePreparations.get index).edge 1))
    (referenceDefined : Filling.Defined referenceCurves)
    (referenceProgram : Fin referenceCount → RefinementProgram)
    (referenceAdmitted : ∀ index, (referenceProgram index).Admits
      (Filling.coefficient referencePreparations index))
    (pairs : List (Slot owner × Fin referenceCount)) (referenceWord : List (Fin referenceCount))
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (opposite : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 →
      Filling.coefficient referencePreparations pair.2 time =
        -Filling.coefficient preparations pair.1.code (1 - time))
    (referenceOpposite : ∀ pair ∈ pairs, (referencePreparations.get pair.2).edge =
      (Path.Filling.path paths pair.1).affine 1 (-1) 0 1)
    (physicalVertices : Fin vertexCount → Canonical)
    (_sourcePoints : ∀ slot : Slot owner,
      (curves slot.code).point 0 = physicalVertices slot.edge.start ∧
        (curves slot.code).point 1 = physicalVertices slot.edge.finish)
    (referenceEdges : Fin referenceCount → Stokes.OrientedEdge vertexCount)
    (_referencePoints : ∀ index,
      (referenceCurves index).point 0 = physicalVertices (referenceEdges index).start ∧
        (referenceCurves index).point 1 = physicalVertices (referenceEdges index).finish)
    (start finish : Fin vertexCount)
    (_leftEndpoints : PathEndpoints (fun slot : Slot owner => slot.edge.start) (fun slot => slot.edge.finish)
      left start finish)
    (_referenceEndpoints : PathEndpoints (fun index => (referenceEdges index).start)
      (fun index => (referenceEdges index).finish) referenceWord start finish)
    (prefixStart : physicalVertices start = (1 : Canonical))
    (first : Turning.Reduction firstPrepared kernel 1) (second : Turning.Reduction secondPrepared kernel 1)
    (third : Turning.Reduction thirdPrepared kernel 1) (fourth : Turning.Reduction fourthPrepared kernel 1)
    (word : List Bool) (prefixLift : Lifted (1 : Rational))
    (prefix_eq : prefixLift = prefixTurn first second third fourth word)
    (correction : Lifted.Correction
      (Lifted.sum (by decide) (fun index => (referenceComparisons.get index).traversal.turn) referenceWord)
      (Lifted.compose prefixLift (Lifted.sum (by decide)
        (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) left)))
    {input : CoherentNamed} (source target : Chart.Anchored.AnchoredChart input)
    (_input_eq : input = CoherentNamed.Coherence.exact (physicalVertices finish))
    (sourceOutput targetOutput : CoherentNamed)
    (sourceOutput_eq : sourceOutput = source.output) (targetOutput_eq : targetOutput = target.output)
    (sourceStart targetStart : CoherentNamed)
    (sourcePath : PrimitivePath sourceStart sourceOutput) (targetPath : PrimitivePath targetStart targetOutput)
    (sourcePrograms : sourcePath.programs = referenceWord.map referenceProgram)
    (targetPrograms : targetPath.programs = left.map (Triangulation.program programs))
    (joiningPath : PrimitivePath sourceStart targetStart)
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (periodStart periodFinish : CoherentNamed) (_periodStart_eq : periodStart = seed.output)
    (_periodFinish_eq : periodFinish = terminal.output)
    (period : PrimitivePath periodStart periodFinish)
    (backward : PrimitivePath periodFinish periodStart) (backward_eq : backward = period.reverseParameter)
    (_periodPrograms : period.programs = (unitLoop seed).2.programs)
    (sourceInitial targetInitial : Chart.Anchored.AnchoredChart
      (CoherentNamed.Coherence.exact (physicalVertices start)))
    (_sourceStart_eq : sourceStart = sourceInitial.output) (_targetStart_eq : targetStart = targetInitial.output)
    (_seed_eq : seed = sourceInitial.castExact prefixStart)
    (joiningPrograms : joiningPath.programs = prefixPrograms period backward word) :
    { _reading : Equivalence.NamedEquivalent (Chart.Transition.transition source target).name
        (Multiple.intMultiple correction.value period.integralSum).name //
      correction.value = prefixCount word ∧
      (∀ slot : Slot owner, ∀ time, 0 ≤ time → time ≤ 1 → (curves slot.code).point time ≠ 0) ∧
        Path.Filling.boundaryCrossings comparisons = 0 ∧
        sumFin (fun index => (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 ∧
        ∀ index time, 0 ≤ time → time ≤ 1 → (referenceCurves index).point time ≠ 0 } := by
  have outer := Path.Filling.outer_turns_eq (by decide : (0 : Rational) < 1) checked comparisons
    endpoints unit oppositePaths imaginary certificates left
    (fun index => (referencePreparations.get index).edge) (fun index => referenceComparisons.get index)
    pairs referenceWord reference_eq partition referenceOpposite
  have prefixReading := prefix_eq.trans (prefixTurn_readback first second third fourth word)
  have targetReading : Lifted.compose prefixLift (Lifted.sum (by decide)
      (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) left) =
      Lifted.compose (Lifted.sum (by decide)
        (fun index => (referenceComparisons.get index).traversal.turn) referenceWord)
        (Lifted.integerTurns (by decide) (prefixCount word)) := by
    rewrite [prefixReading, outer, Lifted.compose_comm]
    rfl
  have count : correction.value = prefixCount word := by
    have winding := congrArg Lifted.winding targetReading
    rewrite [Lifted.compose_integerTurns] at winding
    change (Lifted.compose prefixLift (Lifted.sum (by decide)
      (fun slot => (Path.Filling.comparison comparisons slot).traversal.turn) left)).winding =
      (Lifted.sum (by decide) (fun index => (referenceComparisons.get index).traversal.turn)
        referenceWord).winding + prefixCount word at winding
    have reading := correction.value_eq
    omega0
  have compared := Filling.wordComparison preparations paths path_eq comparisons defined
    checked vertices endpoints unit oppositePaths imaginary certificates programs values samples admitted
    internalOpposite left referencePreparations referenceComparisons referenceDefined referenceProgram referenceAdmitted
    pairs referenceWord reference_eq partition opposite
  have same : Equivalence.NamedEquivalent sourcePath.integralSum.name targetPath.integralSum.name := by
    rewrite [sourcePath.integralSum_eq_outputSum, targetPath.integralSum_eq_outputSum, sourcePrograms, targetPrograms]
    exact compared.val.symm
  have transition := Chart.Primitive.transition_of_integrals_eq source target sourceOutput targetOutput
    sourceOutput_eq targetOutput_eq sourceStart targetStart sourcePath targetPath joiningPath same
  have joining : Equivalence.NamedEquivalent joiningPath.integralSum.name
      (Multiple.intMultiple correction.value period.integralSum).name := by
    rewrite [joiningPath.integralSum_eq_outputSum, joiningPrograms, count]
    exact prefix_output period backward backward_eq word
  exact ⟨transition.trans joining, count, compared.property⟩

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
