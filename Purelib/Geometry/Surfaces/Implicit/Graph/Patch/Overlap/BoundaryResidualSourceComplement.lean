module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualInspection
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualComparison
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Geometry.Triangles.ClippedTriangle.Fan
import Purelib.Tactic.Ring

/-! # The unassigned pieces of an original projected source face -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares
  (coordinateSum_map_eq_sumFin coordinateSum_map_flatten_ofFn coordinateSum_map_ofFn)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles.BoxRefinement.AreaAlignment (BoundaryInspection inspectSegments)
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (TriangleScan)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (areaSum_append)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

set_option genInjectivity false in
/-- The original projected source face cut by the exact target atoms previously assigned to it.

The proposed complementary pieces are the wholly unassigned children
of this source cut. Its directed-boundary inspection retains the
remaining segments whenever the original and reconstructed source
boundaries disagree.
-/
public structure SourceComplement (original : CoordinateTriangle) (assigned : List CoordinateTriangle) where
  /-- The entire original source cut and its exact assigned-atom tests. -/
  cut : TriangleScan (fun atom : Fin assigned.length => assigned.get atom) original
  /-- The actual cut pieces with no containing assigned target atom. -/
  remainder : List CoordinateTriangle
  /-- Every retained complementary piece comes from the exact original source cut. -/
  remainder_eq : remainder = Bound.unassigned cut
  /-- The exact directed comparison recovers the original source area on success. -/
  boundary : BoundaryInspection [original] (assigned ++ remainder)

namespace SourceComplement

variable {original : CoordinateTriangle} {assigned : List CoordinateTriangle}

/-- Cut the original source face against the same retained assigned target atoms. -/
public def inspect (original : CoordinateTriangle) (assigned : List CoordinateTriangle) :
    SourceComplement original assigned :=
  let cut := TriangleScan.inspect (fun atom : Fin assigned.length => assigned.get atom) original
  let remainder := Bound.unassigned cut
  ⟨cut, remainder, rfl, inspectSegments [original] (assigned ++ remainder)⟩

/-- An accepted source complement recovers the exact original signed triangle weight. -/
public theorem area_eq (saved : SourceComplement original assigned) (matched : saved.boundary.residual = []) :
    triangleArea original = CoordinateFan.areaSum assigned + CoordinateFan.areaSum saved.remainder := by
  have equal := saved.boundary.area_eq matched
  rw [areaSum_append] at equal
  change triangleArea original + 0 = _ at equal
  calc
    triangleArea original = triangleArea original + 0 := by ring1
    _ = _ := equal

/-- The exact constant original source tag factors across both assigned and complementary signed weights. -/
public theorem reading_eq (saved : SourceComplement original assigned) (matched : saved.boundary.residual = [])
    (value : Rational) :
    triangleArea original * value = CoordinateFan.areaSum assigned * value +
      CoordinateFan.areaSum saved.remainder * value := by
  rw [saved.area_eq matched]
  ring1

end SourceComplement

variable {equation : Sparse Rational 3} {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Patch equation firstBox firstAxis} {last : Patch equation lastBox lastAxis}
  {ranges : DerivativeRanges equation firstBox} {residual : Rational}
  {sourceCount stripCount faceCount : Nat}
  {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ i, Subedge first (triangles i) (sides i)}
  {projected : Fin sourceCount → CoordinateTriangle}
  {bounds : ∀ i, Bound (edges i) ranges residual} {faces : Fin faceCount → CoordinateTriangle}

namespace Arrangement

/-- Prepare the actual complementary source pieces from the accepted original target occurrences of one source face. -/
public def inspectSourceComplement (scans : Arrangement projected bounds last faces)
    (complete : scans.Complete) (face : Fin sourceCount) : SourceComplement (projected face)
      ((sourceOccurrences scans.get complete face).map fun atom => (scans.get atom.1).work.leaves.get atom.2) :=
  SourceComplement.inspect _ _

/-- The actual source complements remain indexed by their original source occurrences and target assignments. -/
public abbrev SourceComplements (scans : Arrangement projected bounds last faces)
    (complete : scans.Complete) :=
  DependentVector (fun face => SourceComplement (projected face)
    ((sourceOccurrences scans.get complete face).map fun atom => (scans.get atom.1).work.leaves.get atom.2))

/-- Materialize the actual source complement family once, with each original source face and target occurrence list. -/
public def inspectSourceComplements (scans : Arrangement projected bounds last faces)
    (complete : scans.Complete) : scans.SourceComplements complete :=
  DependentVector.ofFn (scans.inspectSourceComplement complete)

/-- Check each cached original source boundary, retaining the original index when directed edges remain. -/
public def SourceComplements.verify {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete) :
    FiniteCheck (fun face => (complements.get face).boundary.residual = []) :=
  letI : DecidablePred (fun face => (complements.get face).boundary.residual = []) :=
    fun face => (complements.get face).boundary.checked
  FiniteCheck.check fun face => (complements.get face).boundary.residual = []

/-- Read all complementary signed weights at their own original source tags. -/
public def sourceResidueReading {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete)
    (values : Fin sourceCount → Rational) : Rational :=
  sumFin (fun face => CoordinateFan.areaSum (complements.get face).remainder * values face)

/-- Enumerate the retained complementary pieces in original source-face and within-face order. -/
public def sourceResidueOccurrences {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete) :
    List ((face : Fin sourceCount) × Fin (complements.get face).remainder.length) :=
  (List.ofFn fun face => List.ofFn fun atom : Fin (complements.get face).remainder.length => ⟨face, atom⟩).flatten

/-- Cut the actual complementary pieces by the original strip enclosures, retaining their parent indices. -/
public def inspectSourceResidue {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete) :
    Arrangement (Fin.elim0 : Fin 0 → CoordinateTriangle) bounds last
      (fun index : Fin (sourceResidueOccurrences complements).length =>
        let occurrence := (sourceResidueOccurrences complements).get index
        (complements.get occurrence.1).remainder.get occurrence.2) :=
  let occurrences := sourceResidueOccurrences complements
  Arrangement.inspect Fin.elim0 bounds last fun index =>
    let occurrence := occurrences.get index
    (complements.get occurrence.1).remainder.get occurrence.2

/-- Flattening retains each complementary signed weight times the tag of its same original source face. -/
public theorem sourceResidueReading_eq {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete)
    (values : Fin sourceCount → Rational) :
    let occurrences := sourceResidueOccurrences complements
    sourceResidueReading complements values =
      sumFin (fun index : Fin occurrences.length =>
        let occurrence := occurrences.get index
        triangleArea ((complements.get occurrence.1).remainder.get occurrence.2) * values occurrence.1) := by
  intro occurrences
  let read (occurrence : (face : Fin sourceCount) × Fin (complements.get face).remainder.length) :=
    triangleArea ((complements.get occurrence.1).remainder.get occurrence.2) * values occurrence.1
  change _ = sumFin (fun index : Fin occurrences.length => read (occurrences[index.val]'index.isLt))
  rw [← coordinateSum_map_eq_sumFin occurrences read]
  unfold occurrences sourceResidueOccurrences sourceResidueReading
  rw [coordinateSum_map_flatten_ofFn]
  apply sumFin_congr
  intro source
  rw [coordinateSum_map_ofFn, CoordinateBoundary.areaSum_eq_sumFin, ← sumFin_mul_right]
  rfl

variable {lastRanges : DerivativeRanges equation lastBox} {jet : PolynomialJet lastRanges}

/-- Pay the same signed source complement through the checked original strip placements. -/
public theorem abs_sourceResidue_le {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (complements : scans.SourceComplements complete)
    (residueComplete : (inspectSourceResidue complements).Complete)
    (strips : (inspectSourceResidue complements).StripChecks residueComplete)
    (stripsPaid : ∀ strip, strips.Complete strip)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational)
    (sourceInside : ∀ source, lastBox.Contains (sourceTags source)) :
    Fraction.abs (sourceResidueReading complements
      (fun source => last.orientedFullTurnAt jet grid (sourceTags source))) ≤
      sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange jet grid).val.magnitude := by
  let occurrences := sourceResidueOccurrences complements
  let tags := fun index : Fin occurrences.length => sourceTags (occurrences.get index).1
  have paid := abs_assignedReading_sub_le residueComplete (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun strip => (strips.get strip).1) (fun strip => (strips.payment strip (stripsPaid strip)).1)
    (fun strip => (strips.payment strip (stripsPaid strip)).2) variation grid
    (fun i => i.elim0) tags (fun i => i.elim0) (fun index => sourceInside (occurrences.get index).1)
  rw [sourceResidueReading_eq]
  let total := sumFin fun index : Fin occurrences.length =>
    let occurrence := occurrences.get index
    triangleArea ((complements.get occurrence.1).remainder.get occurrence.2) *
      last.orientedFullTurnAt jet grid (tags index)
  change Fraction.abs (total - 0) ≤ 0 + _ at paid
  rw [show total - 0 = total by ring1, Fraction.Field.zero_add] at paid
  exact paid

/-- Compare the independent signed sums while retaining the exact unmatched source reading.

Each original source face is reconstructed by its actual assigned
and complementary pieces. The bound retags only the assigned atoms,
includes the independently checked target strips, and keeps all
source complements signed at their original tags before taking an
absolute value. A separate source-strip certificate can bound that
same retained signed reading.
-/
public theorem abs_independentReading_add_sourceResidue_le
    (scans : Arrangement projected bounds last faces) (complete : scans.Complete)
    (complements : scans.SourceComplements complete)
    (sourcesPaid : ∀ face, (complements.get face).boundary.residual = [])
    (strips : scans.StripChecks complete) (stripsPaid : ∀ strip, strips.Complete strip)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational) (targetTags : Fin faceCount → Fin 3 → Rational)
    (sourceInside : ∀ source, lastBox.Contains (sourceTags source))
    (targetInside : ∀ face, lastBox.Contains (targetTags face)) :
    let sourceValue := fun i => last.orientedFullTurnAt jet grid (sourceTags i)
    let targetValue := fun i => last.orientedFullTurnAt jet grid (targetTags i)
    Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) -
      sumFin (fun i => triangleArea (projected i) * sourceValue i) +
      sourceResidueReading complements sourceValue) ≤
        sumFin (sourceRetagCost (scans := scans.get) complete variation grid sourceTags targetTags) +
        sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange jet grid).val.magnitude := by
  intro sourceValue targetValue
  let sourceWeight := fun face => triangleArea (projected face) - CoordinateFan.areaSum (complements.get face).remainder
  have sourceRead (face : Fin sourceCount) : sourceWeight face = CoordinateFan.areaSum
      ((sourceOccurrences scans.get complete face).map fun atom => (scans.get atom.1).work.leaves.get atom.2) := by
    dsimp only [sourceWeight]
    rw [(complements.get face).area_eq (sourcesPaid face)]
    ring1
  have paid := abs_assignedReading_sub_le complete sourceWeight sourceRead
    (fun strip => (strips.get strip).1) (fun strip => (strips.payment strip (stripsPaid strip)).1)
    (fun strip => (strips.payment strip (stripsPaid strip)).2) variation grid
    sourceTags targetTags sourceInside targetInside
  let original := sumFin (fun i => triangleArea (projected i) * sourceValue i)
  let assigned := sumFin (fun i => sourceWeight i * sourceValue i)
  let remainder := sourceResidueReading complements sourceValue
  have read : original = assigned + remainder := by
    unfold original assigned remainder sourceResidueReading
    rw [← sumFin_add]
    apply sumFin_congr
    intro face
    dsimp only [sourceWeight]
    ring1
  change Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) - original + remainder) ≤ _
  rw [read, show sumFin (fun i => triangleArea (faces i) * targetValue i) - (assigned + remainder) + remainder =
    sumFin (fun i => triangleArea (faces i) * targetValue i) - assigned by ring1]
  exact paid

/-- Both original strip banks pay the signed discrepancy of the independently cut projected partitions.

Successful geometry recovers each original directed projected source
face using the same assigned target atoms and its actual complementary
pieces. The target and source strip checks each pay their own signed
reading. The target retagging charge applies only to the paired atoms.
-/
public theorem abs_independentReading_sub_le_of_complements
    (scans : Arrangement projected bounds last faces) (complete : scans.Complete)
    (complements : scans.SourceComplements complete)
    (sourcesPaid : ∀ face, (complements.get face).boundary.residual = [])
    (targetStrips : scans.StripChecks complete) (targetStripsPaid : ∀ strip, targetStrips.Complete strip)
    (residueComplete : (inspectSourceResidue complements).Complete)
    (sourceStrips : (inspectSourceResidue complements).StripChecks residueComplete)
    (sourceStripsPaid : ∀ strip, sourceStrips.Complete strip)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational) (targetTags : Fin faceCount → Fin 3 → Rational)
    (sourceInside : ∀ source, lastBox.Contains (sourceTags source))
    (targetInside : ∀ face, lastBox.Contains (targetTags face)) :
    let sourceValue := fun i => last.orientedFullTurnAt jet grid (sourceTags i)
    let targetValue := fun i => last.orientedFullTurnAt jet grid (targetTags i)
    let stripFee := sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange jet grid).val.magnitude
    Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) -
      sumFin (fun i => triangleArea (projected i) * sourceValue i)) ≤
        sumFin (sourceRetagCost (scans := scans.get) complete variation grid sourceTags targetTags) +
        stripFee + stripFee := by
  intro sourceValue targetValue stripFee
  have adjusted := scans.abs_independentReading_add_sourceResidue_le complete complements sourcesPaid
    targetStrips targetStripsPaid variation grid sourceTags targetTags sourceInside targetInside
  have residue := abs_sourceResidue_le complements residueComplete sourceStrips sourceStripsPaid
    variation grid sourceTags sourceInside
  let difference := sumFin (fun i => triangleArea (faces i) * targetValue i) -
    sumFin (fun i => triangleArea (projected i) * sourceValue i)
  let omitted := sourceResidueReading complements sourceValue
  change Fraction.abs (difference + omitted) ≤ _ at adjusted
  change Fraction.abs omitted ≤ stripFee at residue
  change Fraction.abs difference ≤ _
  rw [show difference = (difference + omitted) + -omitted by ring1]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct adjusted ?_)
  rw [Bounds.Abs.abs_neg_direct]
  exact residue

end Arrangement
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge
