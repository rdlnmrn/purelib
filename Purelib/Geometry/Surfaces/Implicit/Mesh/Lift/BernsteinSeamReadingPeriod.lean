module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Seam.Reading
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Tactic.Ring

/-!
# Bernstein seam payments in the original face and vertex-link balance

An atlas retains its original signed curvature, side and sector reads.
A separate comparison can connect each native side to the polynomial
affine-side reference. The existing Euler allowance then uses the same
face and vertex terms with the certified Bernstein seam envelopes.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.BoundaryBank

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_map_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth : Nat} {proposal : MeshProposal prepared.flat.source}

/-- Add the two original native side reading differences at every retained opposed seam occurrence. -/
public def sideComparisonSum (mesh : SectionMesh proposal) (sideError : Corner mesh.owner → Rational) :
    Rational :=
  sumFinBalanced fun index =>
    let pair := mesh.manifold.incidence.internalCornerPair index
    sideError pair.1 + sideError pair.2

/-- The original atlas's absolute seam sum is bounded by the Bernstein seam and actual side-comparison sums.

The two retained readings may use different native tags. Each side
payment compares its own atlas read to its affine reference, before the
paired-side normal and clock allowance is applied at that same incidence.
-/
public theorem periodSamples_seams_le (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (saved : PeriodSamples mesh.manifold)
    (factor : Fin mesh.owner.internalEdges.length → Rational → Rational)
    (positive : ∀ (index : Fin mesh.owner.internalEdges.length) (tag : Fin clock.cells.length),
      0 < factor index (clock.cells[tag.val]'tag.isLt).start)
    (admitted : ∀ index, bank.PairAdmitted mesh clock index)
    (sideError : Corner mesh.owner → Rational)
    (sideClose : ∀ corner, Fraction.abs (saved.geodesic corner - bank.side (mesh := mesh) period clock corner) ≤
      sideError corner) :
    (mesh.manifold.incidence.internalCornerPairs.map fun pair => Fraction.abs (saved.seamResidual pair)).sum ≤
      bank.allowanceSum mesh period clock factor + sideComparisonSum mesh sideError := by
  rw [mesh.manifold.incidence.internalCornerPairs_original, ← coordinateSum_eq_sum, coordinateSum_map_ofFn,
    bank.allowanceSum_eq, sideComparisonSum, sumFinBalanced_eq, ← sumFin_add]
  apply sumFin_le
  intro index
  let pair := mesh.manifold.incidence.internalCornerPair index
  let first := saved.geodesic pair.1
  let last := saved.geodesic pair.2
  let firstRef := bank.side (mesh := mesh) period clock pair.1
  let lastRef := bank.side (mesh := mesh) period clock pair.2
  rw [saved.seamResidual_eq]
  change Fraction.abs (first + last) ≤
    bank.seamAllowance mesh period clock index (factor index) + (sideError pair.1 + sideError pair.2)
  rw [show first + last = (firstRef + lastRef) + ((first - firstRef) + (last - lastRef)) by ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (bank.seam_abs_le mesh period clock index (factor index)
      (positive index) (admitted index)) ((abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct (sideClose pair.1) (sideClose pair.2))))

/-- The existing face and vertex-link Euler balance accepts the paid Bernstein absolute seam sum.

The observed signed area and sector defects remain those of the supplied
atlas. The seam term alone is replaced by the actual affine reference
envelope and the native side comparison payments in the same units.
-/
public theorem periodSamples_total_abs_le (mesh : SectionMesh proposal) (bank : BoundaryBank prepared depth)
    (period : BoundaryPeriod) (clock : Quadrature) (saved : PeriodSamples mesh.manifold)
    (factor : Fin mesh.owner.internalEdges.length → Rational → Rational)
    (positive : ∀ (index : Fin mesh.owner.internalEdges.length) (tag : Fin clock.cells.length),
      0 < factor index (clock.cells[tag.val]'tag.isLt).start)
    (admitted : ∀ index, bank.PairAdmitted mesh clock index)
    (sideError : Corner mesh.owner → Rational)
    (sideClose : ∀ corner, Fraction.abs (saved.geodesic corner - bank.side (mesh := mesh) period clock corner) ≤
      sideError corner) :
    Fraction.abs (saved.total - (mesh.euler : Rational)) ≤
      ((List.ofFn fun face : Fin prepared.flat.faceCount => face).map
        (fun face => Fraction.abs (saved.faceResidual face))).sum +
        (bank.allowanceSum mesh period clock factor + sideComparisonSum mesh sideError) +
        (mesh.manifold.interiorVertices.map fun vertex => Fraction.abs (saved.vertexDefect vertex)).sum := by
  rw [mesh.euler_eq_owner]
  refine saved.abs_total_sub_euler_le.trans ?_
  rw [saved.allowance_eq]
  exact Arithmetic.add_le_add_right_direct (Arithmetic.add_le_add_direct le_rfl
    (bank.periodSamples_seams_le mesh period clock saved factor positive admitted sideError sideClose)) _

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.BoundaryBank
