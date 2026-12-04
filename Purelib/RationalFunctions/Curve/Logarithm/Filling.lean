module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Integration.Program.Gaussian.Triangulation
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling
import Purelib.Data.Vector.Dependent

/-!
# Physical source words on supplied finite fillings

The original curve-indexed preparations retain their genuine derivative
and polynomial-path caches. Source coefficients read those same tangents
and physical points. Actual half-plane filling certificates and independent
scans certify zero exclusion and geometric cancellation, while finite local
primitive samples and opposite admissions derive source-word agreement.
There is no automatic filling recognition or arbitrary source classification.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Filling

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.FiniteSum.Fin

variable {vertexCount faceCount referenceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}

/-- Original curve-indexed preparations retain one supplied derivative and path cache per occurrence. -/
abbrev Preparations {count : Nat} (curves : Fin count → RationalCurve) :=
  DependentVector (fun index => Turning.Prepared (curves index) 0 1)

/-- Read the genuine physical logarithmic differential from the supplied original preparation. -/
@[expose] def coefficient {count : Nat} {curves : Fin count → RationalCurve}
    (preparations : Preparations curves) (index : Fin count) (time : Rational) : Canonical :=
  (preparations.get index).differential.tangent time / (curves index).point time

/-- The actual supplied curve denominator is nonzero throughout each retained unit cell. -/
abbrev Defined {count : Nat} (curves : Fin count → RationalCurve) : Prop :=
  ∀ index time, 0 ≤ time → time ≤ 1 → (curves index).denominatorAt time ≠ 0

/-- Every source cell's actual physical point is excluded from zero by its original retained scan. -/
theorem point_nonzero {curves : Fin (slotCount owner) → RationalCurve}
    (preparations : Preparations curves) (paths : Path.Filling.Paths owner)
    (path_eq : ∀ index, paths index = (preparations.get index).edge)
    (comparisons : Path.Filling.Comparisons paths 1) (unit : Path.Filling.UnitParameters paths)
    (defined : Defined curves) (slot : Slot owner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : (curves slot.code).point time ≠ 0 := by
  have comparison := (comparisons.get slot.code).cast (path_eq slot.code)
  apply (preparations.get slot.code).point_nonzero_of_comparison 1 comparison time _
    (defined slot.code time lower upper)
  rewrite [← path_eq slot.code]
  exact ⟨((unit slot).1.symm ▸ lower), ((unit slot).2.symm ▸ upper)⟩

/-- A certified view of the actual source comparison retains physical zero exclusion and original raw cancellation.

This is the original operational comparison with proved geometric facts;
it introduces no second source, path, topology or observer owner.
-/
abbrev WordComparison {curves : Fin (slotCount owner) → RationalCurve}
    (paths : Path.Filling.Paths owner) (comparisons : Path.Filling.Comparisons paths 1)
    (programs : Triangulation.Programs owner) (left : List (Slot owner))
    (referenceProgram : Fin referenceCount → RefinementProgram) (referenceWord : List (Fin referenceCount))
    (referenceCurves : Fin referenceCount → RationalCurve) :=
  { _comparison : Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (left.map (Triangulation.program programs))).name
      (RefinementProgram.outputSum (referenceWord.map referenceProgram)).name //
    (∀ slot : Slot owner, ∀ time, 0 ≤ time → time ≤ 1 → (curves slot.code).point time ≠ 0) ∧
      Path.Filling.boundaryCrossings comparisons = 0 ∧
      sumFin (fun index => (Path.Filling.path paths (.boundary index)).doubledWinding) = 0 ∧
      ∀ index time, 0 ≤ time → time ≤ 1 → (referenceCurves index).point time ≠ 0 }

/-- Derive an actual physical source-word comparison from local primitives and original filling occurrences.

Both independent source banks and all original scans are retained. The
coefficient admissions concern the same supplied quotient derivatives and
physical curves. True reversed coefficients identify separate opposite
programs; no output balance, winding or period equality is an input.
-/
def wordComparison {curves : Fin (slotCount owner) → RationalCurve}
    (preparations : Preparations curves) (paths : Path.Filling.Paths owner)
    (path_eq : ∀ index, paths index = (preparations.get index).edge)
    (comparisons : Path.Filling.Comparisons paths 1) (defined : Defined curves)
    (checked : Incidence gluing) (vertices : Fin vertexCount → Pair Rational 1)
    (endpoints : Path.Filling.Endpoints paths vertices) (unit : Path.Filling.UnitParameters paths)
    (oppositePaths : Path.Filling.Opposite paths) (imaginary : Fin faceCount → Bool)
    (certificates : Path.Filling.Certificates checked comparisons imaginary)
    (programs : Triangulation.Programs owner) (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : Triangulation.FacePrimitiveSamples checked programs values)
    (admitted : ∀ slot, (Triangulation.program programs slot).Admits (coefficient preparations slot.code))
    (internalOpposite : ∀ index time, 0 ≤ time → time ≤ 1 →
      coefficient preparations (Slot.interior index true).code time =
        -coefficient preparations (Slot.interior index false).code (1 - time))
    (left : List (Slot owner)) {referenceCurves : Fin referenceCount → RationalCurve}
    (referencePreparations : Preparations referenceCurves)
    (referenceComparisons : DependentVector (fun index =>
      Path.Winding.Comparison (referencePreparations.get index).edge 1))
    (referenceDefined : Defined referenceCurves) (referenceProgram : Fin referenceCount → RefinementProgram)
    (referenceAdmitted : ∀ index, (referenceProgram index).Admits (coefficient referencePreparations index))
    (pairs : List (Slot owner × Fin referenceCount)) (referenceWord : List (Fin referenceCount))
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (opposite : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 →
      coefficient referencePreparations pair.2 time = -coefficient preparations pair.1.code (1 - time)) :
    WordComparison (curves := curves) paths comparisons programs left referenceProgram referenceWord referenceCurves :=
  ⟨Triangulation.word_output_equivalent checked programs values samples
      (fun slot => coefficient preparations slot.code) admitted internalOpposite
      left referenceProgram (coefficient referencePreparations) referenceAdmitted
      pairs referenceWord reference_eq partition opposite,
    point_nonzero preparations paths path_eq comparisons unit defined,
    Path.Filling.boundary_crossings_eq_zero checked comparisons endpoints unit oppositePaths imaginary certificates,
    Path.Filling.boundary_raw_eq_zero checked comparisons endpoints unit oppositePaths imaginary certificates,
    fun index time lower upper => (referencePreparations.get index).point_nonzero_of_comparison
      1 (referenceComparisons.get index) time
      (by rewrite [(referencePreparations.get index).edge_start, (referencePreparations.get index).edge_stop]
          exact ⟨lower, upper⟩)
      (referenceDefined index time lower upper)⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Filling
