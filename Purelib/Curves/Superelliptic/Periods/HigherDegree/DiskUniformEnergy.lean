module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialWidth.Chord

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Lipschitz
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Tactic.Ring

/-! # Depth-independent uniform infinity-disk energy reserves for normalized directions

Establishes that every oriented infinity-disk rim preparation obeys the
depth-independent `uniformDiskSlope` quadratic lower bound and pays the
closed-surface energy reserve uniformly across all normalized directions
and all infinity model stages.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Algebra.FiniteSum.Rational.Order
  Purelib.Data Purelib.Data.Rat.Fraction.Order Purelib.Geometry.Rational Purelib.Integration.Energy
  Purelib.Topology.Polygon Purelib.Topology.Surface.Sewing
  Purelib.Curves.Superelliptic.Branches.Neighborhoods Purelib.Curves.Superelliptic.Charts.Infinity
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle (primitiveTriangleEnergy triangleEnergy)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open RootProducts RootProducts.ComponentCoordinates ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

/-- Translating all three primitive corners by the same center preserves signed triangle energy. -/
private theorem translated_disk_energy (first second third center : Canonical) :
    primitiveTriangleEnergy (energyPrimitivePoint (first - center))
      (energyPrimitivePoint (second - center)) (energyPrimitivePoint (third - center)) =
    primitiveTriangleEnergy (energyPrimitivePoint first)
      (energyPrimitivePoint second) (energyPrimitivePoint third) := by
  rw [AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy,
    AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy]
  exact congrArg₂ AffineTriangle.crossEnergy (by ring1) (by ring1)

/-- Scalar inequality `d ≤ (d + 1)^2` for nonnegative `d`, factored outside dependent telescopes. -/
private theorem diag_le_succ_sq {d : Rational} (hd : 0 ≤ d) : d ≤ (d + 1) ^ 2 := by
  have extra : 0 ≤ d ^ 2 + d + 1 :=
    add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct d) hd) (by decide)
  exact ((_root_.add_zero d).symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl d) extra)).trans_eq
    (by ring1)

/-- Associativity helper `(2 * s) * (m * l) = (2 * s * m) * l` outside dependent telescopes. -/
private theorem mul_assoc_disk_loss (s m l : Rational) : (2 * s) * (m * l) = (2 * s * m) * l := by ring1

set_option cleanup.letToHave false in
/-- An oriented infinity disk pays its depth-independent `uniformDiskSlope` quadratic lower bound. -/
private theorem disk_signedEnergy_lower_of_uniformDiskSlope {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    (rows : curve.RowPolynomials coefficients)
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    {chart : Fin products.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → ChartParameter (prepareReciprocals charts rows 3) chart}
    {observationStage modelStage : Nat}
    (saved : (prepareReciprocals charts rows 3).DiskRimPreparation chart disk rim observationStage modelStage)
    (wordPos : 0 < word.length)
    (ordered : ∀ position : Fin word.length, (word.get position).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).start)
    (unique : Function.Injective (fun position : Fin word.length => (word.get position).start))
    (oriented : ∀ face : Fin disk.1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2)) :
    -(2 * uniformDiskSlope charts * saved.rimQuadrance) ≤ saved.signedEnergy := by
  let retained := prepareReciprocals charts rows 3
  let box := (retained.seed chart).domain
  let primitive := saved.2.2.1.1.val.primitive
  let poly := primitive.value
  let slope := uniformDiskSlope charts
  have slopeNonneg : 0 ≤ slope := uniformDiskSlope_nonnegative charts
  have lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (poly.eval a - poly.eval b) ≤ slope * normSq (a - b) := by
    intro a b ha hb
    have hMixed : saved.2.2.1.1.val = retained.prepareMixed chart modelStage := saved.2.2.1.1.property
    have hEval : poly.eval a - poly.eval b =
        (retained.prepareMixed chart modelStage).primitive.value.eval a -
          (retained.prepareMixed chart modelStage).primitive.value.eval b :=
      congrArg (fun m : retained.Mixed chart modelStage =>
        m.primitive.value.eval a - m.primitive.value.eval b) hMixed
    exact (congrArg normSq hEval).trans_le
      (disk_increment_le_uniformDiskSlope charts bounded rows chart modelStage hb ha)
  let radiusCenter := charts.site.val.center
  let read (position : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm position)).val
  let coordinate := disk.vertexReading radiusCenter read
  let mesh := disk.2.val.triangulation
  let includeVertex := Fin.castAdd (n := original) count
  let includeEdge := VertexSewing.OrientedEdge.map includeVertex
  let edge (position : Fin word.length) := includeEdge (word.get position)
  have edgeWord : word.map includeEdge = List.ofFn edge :=
    (congrArg (List.map includeEdge) (List.OfFn.Basic.ofFn_getElem word).symm).trans List.OfFn.Basic.map_ofFn
  have boundary : mesh.boundary = (List.ofFn edge).reverse.map OrientedEdge.reverse :=
    disk.2.property.1.trans (congrArg (fun edges => edges.reverse.map OrientedEdge.reverse) edgeWord)
  have coordRead (face : Fin disk.1.length) (slot : Fin 3) :
      coordinate (corner (mesh.faces face) slot) = saved.cornerPoint face slot :=
    (disk.vertexReading_cornerAtCount ordered unique disk.1.length disk.word_length radiusCenter read face slot).trans
      (saved.cornerPoint_decode face slot).symm
  have startRead (position : Fin word.length) : coordinate (edge position).start = read position :=
    disk.vertexReading_start unique radiusCenter read position
  have finishRead (position : Fin word.length) :
      coordinate (edge position).finish =
        read (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position) :=
    (congrArg (fun label => coordinate (includeVertex label)) (ordered position)).trans (startRead _)
  have pointInside (position : Fin word.length) : box.Contains (read position) :=
    (saved.2.1.val (Fin.cast disk.word_length.symm position)).property
  have boundaryInside (position : Fin word.length) :
      box.Contains (coordinate (edge position).start) ∧ box.Contains (coordinate (edge position).finish) :=
    ⟨(startRead position).symm ▸ pointInside position, (finishRead position).symm ▸ pointInside _⟩
  let span := box.diagonalSq + 1
  have spanNonneg : 0 ≤ span := add_nonneg box.diagonalSq_nonneg (by decide)
  have diameter : box.diagonalSq ≤ span ^ 2 := diag_le_succ_sq box.diagonalSq_nonneg
  have triangle (face : Fin disk.1.length) :
      let native := mesh.faces face
      AffineTriangle.OrientedTriangleSpan box (coordinate native.first) (coordinate native.second)
        (coordinate native.third) span := by
    intro native
    have first : box.Contains (coordinate native.first) := (coordRead face 0).symm ▸ saved.cornerPoint_inside face 0
    have second : box.Contains (coordinate native.second) := (coordRead face 1).symm ▸ saved.cornerPoint_inside face 1
    have third : box.Contains (coordinate native.third) := (coordRead face 2).symm ▸ saved.cornerPoint_inside face 2
    refine ⟨⟨first, (box.normSq_sub_le_diagonalSq second first).trans diameter⟩,
      ⟨second, (box.normSq_sub_le_diagonalSq third second).trans diameter⟩,
      ⟨third, (box.normSq_sub_le_diagonalSq first third).trans diameter⟩, ?_⟩
    change 0 ≤ coordinateTriangleArea (coordinate (corner (mesh.faces face) 0))
      (coordinate (corner (mesh.faces face) 1)) (coordinate (corner (mesh.faces face) 2))
    rw [coordRead face 0, coordRead face 1, coordRead face 2]
    exact oriented face
  have squareRead : sumFin (fun position => normSq (coordinate (edge position).start -
      coordinate (edge position).finish)) = saved.rimQuadrance :=
    (sumFin_congr fun position => congrArg₂ (fun left right => normSq (left - right))
      (startRead position) (finishRead position)).trans (saved.rimQuadrance_eq_saved wordPos).symm
  let evalRead := fun vertex => energyPrimitivePoint (poly.eval (coordinate vertex))
  have cornerValue (face : Fin disk.1.length) (slot : Fin 3) :
      saved.2.2.2.val face slot = poly.eval (coordinate (corner (mesh.faces face) slot)) -
        poly.eval radiusCenter :=
    (saved.cornerPoint_value face slot).trans
      (congrArg (fun point => poly.eval point - poly.eval radiusCenter) (coordRead face slot).symm)
  have exactEnergy (face : Fin disk.1.length) :
      triangleEnergy evalRead (mesh.faces face) =
        primitiveTriangleEnergy (energyPrimitivePoint (saved.2.2.2.val face 0))
          (energyPrimitivePoint (saved.2.2.2.val face 1)) (energyPrimitivePoint (saved.2.2.2.val face 2)) := by
    rw [cornerValue face 0, cornerValue face 1, cornerValue face 2]
    exact (translated_disk_energy _ _ _ _).symm
  have lower := AffineTriangle.triangleEnergy_sum_lower_of_boundary_quadrance_of_lipschitz
    primitive slopeNonneg lipschitz mesh coordinate edge boundary spanNonneg triangle boundaryInside
  exact (congrArg (fun charge => -(2 * slope * charge)) squareRead).symm.trans_le
    (lower.trans_eq (sumFin_congr exactEnergy))

/-- Congruence of `Disk.cornerAtCount` in its rim reading, factored outside heavy telescopes. -/
private theorem cornerAtCount_congr_rim {original count : Nat} {component : Fin count}
    {word : List (OrientedEdge original)} (disk : Disk component word)
    (center : Canonical) (f g : Fin word.length → Canonical)
    (hEq : ∀ pos, f pos = g pos) (face : Fin disk.1.length) (slot : Fin 3) :
    disk.cornerAtCount disk.1.length disk.word_length center f face slot =
      disk.cornerAtCount disk.1.length disk.word_length center g face slot := by
  let readF : Option (Fin word.length) → Canonical := fun opt => opt.elim center f
  let readG : Option (Fin word.length) → Canonical := fun opt => opt.elim center g
  have hF := disk.cornerAtCount_map disk.1.length disk.word_length
    (none : Option (Fin word.length)) some readF face slot
  have hG := disk.cornerAtCount_map disk.1.length disk.word_length
    (none : Option (Fin word.length)) some readG face slot
  refine hF.symm.trans (Eq.trans ?_ hG)
  generalize disk.cornerAtCount disk.1.length disk.word_length
    (none : Option (Fin word.length)) some face slot = sel
  cases sel with
  | none => rfl
  | some pos => exact hEq pos

set_option cleanup.letToHave false in
/-- Transport `disk_reserves_paid_of_uniformDiskSlope` to any normalized `rows` sharing the reference `BoundaryGrid`. -/
public theorem disk_reserves_paid_of_refGrid {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    (rows : curve.RowPolynomials coefficients) {movementStart : Nat}
    (grid : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (refRim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters (prepareReciprocals charts refRows 3) perimeter disk position (chart disk))
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters (prepareReciprocals charts rows 3) perimeter disk position (chart disk))
    (sameRimVal : ∀ disk pos, (rim disk pos).2.2.2.1.val = (refRim disk pos).2.2.2.1.val ∧
      (rim disk pos).2.2.2.2.val = (refRim disk pos).2.2.2.2.val)
    (observationStage modelStage depth : Nat) (enough : depth ≤ fine.1)
    (maximum reserve : Rational) (nonnegative : 0 ≤ maximum)
    (width : quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2)
    (tail : quarterRadius 1 depth ≤ maximum / 2)
    (strict : 2 * uniformDiskSlope charts * maximum * ((sheets : Rational) * 1024 + 1) < reserve) :
    let retained := prepareReciprocals charts rows 3
    let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
      observationStage modelStage).val
    let refRetained := prepareReciprocals charts refRows 3
    let refSaved := (prepareCappedDiskPrimitiveBank charts refRetained perimeter closed chart refRim
      observationStage modelStage).val
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((refRim disk position).2.2.2.1.val, (refRim disk position).2.2.2.2.val)
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk) position
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) observationStage →
    (∀ (disk : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get disk).1.length),
      0 ≤ coordinateTriangleArea ((refSaved.get disk).cornerPoint face 0)
        ((refSaved.get disk).cornerPoint face 1) ((refSaved.get disk).cornerPoint face 2)) →
    (∀ disk, -(2 * uniformDiskSlope charts * (saved.get disk).rimQuadrance) ≤ (saved.get disk).signedEnergy) ∧
      sumFin (fun disk => 2 * uniformDiskSlope charts * (saved.get disk).rimQuadrance) < reserve := by
  intro retained saved refRetained refSaved programs spatial paid oriented
  have sameSample (disk : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt disk).length) :
      (rim disk pos).2.2.2.1.val.sample observationStage =
        (refRim disk pos).2.2.2.1.val.sample observationStage :=
    congrArg (fun p => p.sample observationStage) (sameRimVal disk pos).1
  have samePoint (disk : Fin perimeter.decomposition.components.length)
      (idx : Fin (closed.1.get disk).1.length) :
      ((saved.get disk).2.1.val idx).val = ((refSaved.get disk).2.1.val idx).val :=
    (DiskRimPreparation.point_sample_eq (saved.get disk) idx).trans
      ((sameSample disk (Fin.cast (closed.1.get disk).word_length idx)).trans
        (DiskRimPreparation.point_sample_eq (refSaved.get disk) idx).symm)
  have sameCornerPt (disk : Fin perimeter.decomposition.components.length)
      (face : Fin (closed.1.get disk).1.length) (slot : Fin 3) :
      (saved.get disk).cornerPoint face slot = (refSaved.get disk).cornerPoint face slot := by
    rw [(saved.get disk).cornerPoint_decode face slot, (refSaved.get disk).cornerPoint_decode face slot]
    exact cornerAtCount_congr_rim (closed.1.get disk) charts.site.val.center _ _
      (fun pos => samePoint disk (Fin.cast (closed.1.get disk).word_length.symm pos)) face slot
  constructor
  · intro disk
    refine disk_signedEnergy_lower_of_uniformDiskSlope charts bounded rows (saved.get disk)
      (perimeter.componentWord_positive (perimeter.decomposition.components.get disk))
      (perimeter.componentWordAt_cyclic disk) (perimeter.componentWordAt_start_injective disk) (fun face => ?_)
    rw [sameCornerPt disk face 0, sameCornerPt disk face 1, sameCornerPt disk face 2]
    exact oriented disk face
  · have length := prepareCappedDiskPrimitiveBank_rimLength_lt (grid := grid) (attached := attached)
      sameOrdinary intervals intervalsRead perimeter closed chart refRim observationStage modelStage paid.1 paid.2
    have each := cappedRimMovementAt_chord_le (grid := grid) (attached := attached)
      sameOrdinary intervals intervalsRead perimeter programs observationStage depth enough maximum nonnegative width
      tail paid
    have sameLength (disk : Fin perimeter.decomposition.components.length) :
        (saved.get disk).rimLength = (refSaved.get disk).rimLength := by
      rw [(saved.get disk).rimLength_eq_samples, (refSaved.get disk).rimLength_eq_samples]
      exact sumFin_congr fun pos => by
        dsimp only
        exact congrArg Geometry.Rational.Affine.Segment.ForwardDirection.coordinateLength
          (congrArg₂ (· - ·) (sameSample disk pos) (sameSample disk _))
    have eachRows (disk : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt disk).length) :
        let next := cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos
        Geometry.Rational.Affine.Segment.ForwardDirection.coordinateLength
          ((rim disk pos).2.2.2.1.val.sample observationStage -
            (rim disk next).2.2.2.1.val.sample observationStage) ≤ maximum := by
      intro next
      have hDiffEq :
          (rim disk pos).2.2.2.1.val.sample observationStage -
            (rim disk next).2.2.2.1.val.sample observationStage =
          (refRim disk pos).2.2.2.1.val.sample observationStage -
            (refRim disk next).2.2.2.1.val.sample observationStage :=
        congrArg₂ (· - ·) (sameSample disk pos) (sameSample disk next)
      exact (congrArg Geometry.Rational.Affine.Segment.ForwardDirection.coordinateLength hDiffEq).trans_le
        (each disk pos)
    let slope := uniformDiskSlope charts
    have twoSlope : 0 ≤ 2 * slope := Arithmetic.mul_nonneg_direct (by decide) (uniformDiskSlope_nonnegative charts)
    have factorNonneg : 0 ≤ 2 * slope * maximum := Arithmetic.mul_nonneg_direct twoSlope nonnegative
    have rowPaid (row : Fin perimeter.decomposition.components.length) :
        2 * slope * (saved.get row).rimQuadrance ≤ (2 * slope * maximum) * (refSaved.get row).rimLength :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (((saved.get row).rimQuadrance_le_mul_rimLength (eachRows row)).trans_eq
          (congrArg (maximum * ·) (sameLength row))) twoSlope).trans_eq
        (mul_assoc_disk_loss slope maximum _)
    have sumLe : sumFin (fun row => 2 * slope * (saved.get row).rimQuadrance) ≤
        2 * slope * maximum * ((sheets : Rational) * 1024 + 1) :=
      ((Positivity.sumFin_mono _ _ rowPaid).trans_eq (sumFin_mul_left (2 * slope * maximum) _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct length.le factorNonneg)
    exact sumLe.trans_lt strict

end Purelib.Curves.Superelliptic.Periods.HigherDegree
