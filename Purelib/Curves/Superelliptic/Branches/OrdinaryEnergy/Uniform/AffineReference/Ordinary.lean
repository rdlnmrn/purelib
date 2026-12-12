module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReference.Footprint
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.OrdinaryLoss
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Indices
import Purelib.Algebra.FiniteSum.Rational.Order.Embedding
import Purelib.Algebra.FiniteSum.Fin

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The saved footprint inside the full ordinary affine reference sum -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Mesh.Coordinates (FaceIndex decode encode decode_encode)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Purelib.Integration.Energy

namespace LeafPrimitives

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin sumFin_product_embedding_le weight_sum_nonnegative)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow targetMove targetRow_injective)
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {paidPolynomial : CoefficientPolynomial} {paidBox : Box}
  {primitive : DensePrimitive paidPolynomial paidBox} {center reading : Canonical} {radius epsilon : Rational}
  {saved : PreparedTriangle primitive center radius epsilon reading}

/-- Sum the actual original native affine references of the retained ordinary mask. -/
@[expose] public def ordinaryAffineReference (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (keep : Fin assembly.count → Bool) : Rational :=
  sumFin (fun cell => sumFin (fun index =>
    if keep (assembly.encode cell index) then primitives.nativeAffineReference cell index else 0))

/-- Every retained native affine reference is nonnegative on the actual native orientation. -/
public theorem nativeAffineReference_nonnegative (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :
    0 ≤ primitives.nativeAffineReference cell index :=
  Arithmetic.mul_nonneg_direct ((refined.mesh cell).triangle_positive index).le
    (Gaussian.Norm.Basic.normSq_nonneg _)

/-- The original two bounded half contributions add in their stored order. -/
private theorem twoHalves (values : Fin 2 → Rational) : sumFin values = values 0 + values 1 := by
  rw [sumFin_succ, sumFin_succ]
  change values 0 + (values 1 + 0) = _
  rw [_root_.add_zero]

set_option cleanup.letToHave false in
/-- The full ordinary affine sum bounds the original positive footprint on its actual physical sheet.

The retained column gives the actual fine row, and its continuation
selects one sheet for both halves. Injectivity uses the original finite
decoder and distinct clipping columns, so both native occurrences are
counted once. The selected mask keeps those same native occurrences.
-/
public theorem footprint_ordinary_affine_lower (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (keep : Fin assembly.count → Bool)
    (selected : Fin faces.regulars.length)
    {coarseBudget : Budget (faces.regularAt selected).cell (faces.regularAt selected).clearance degree}
    {coarse : Mesh coarseBudget} (coarseCoordinates : Mesh.Coordinates coarse)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value) (extra : Nat)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseBudget.depth + extra)
    (footprint : saved.DescendantFootprint coarse (refined.mesh selected) extra depthRead
      (Fin.cast coarseCoordinates.count_eq row))
    (mass : sumFin footprint.weight = saved.step ^ 2 / 2)
    (paid : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index, 0 < footprint.weight index →
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine leaf).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get leaf).get moved).polynomial.eval point))
    (retained : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index : Fin footprint.1.val.length, ∀ half : Fin 2,
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        keep (assembly.encode selected (encode fine bank (leaf, moved, half))) = true) :
    saved.affineFootprintFloor ≤ primitives.ordinaryAffineReference assembly keep := by
  let fine := refined.mesh selected
  let bank := coordinates.get selected
  let rowAt (index : Fin footprint.1.val.length) := targetRow footprint bank index
  let sheetAt (index : Fin footprint.1.val.length) :=
    (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
  let entry (index : Fin footprint.1.val.length) (half : Fin 2) : FaceIndex bank :=
    (rowAt index, sheetAt index, half)
  let face (index : Fin footprint.1.val.length) (half : Fin 2) : Fin fine.triangles.length :=
    encode fine bank (entry index half)
  have distinct {first last : Fin footprint.1.val.length} {a b : Fin 2}
      (same : face first a = face last b) : first = last ∧ a = b := by
    have read := (decode_encode fine bank (entry first a)).symm.trans
      ((congrArg (decode fine bank) same).trans (decode_encode fine bank (entry last b)))
    exact ⟨targetRow_injective footprint bank (congrArg Prod.fst read),
      congrArg (fun position : FaceIndex bank => position.2.2) read⟩
  let masked (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) : Rational :=
    if keep (assembly.encode cell index) then primitives.nativeAffineReference cell index else 0
  have nonnegative (cell : Fin faces.regulars.length) (index : Fin (refined.mesh cell).triangles.length) :
      0 ≤ masked cell index := by
    unfold masked
    cases keep (assembly.encode cell index) with
    | false => exact Basic.le_refl 0
    | true => exact primitives.nativeAffineReference_nonnegative cell index
  have select (index : Fin footprint.1.val.length) (half : Fin 2) :
      masked selected (face index half) = primitives.nativeAffineReference selected (face index half) :=
    ite_eq_left (retained index half)
  have bounded := sumFin_product_embedding_le (by decide : 0 < (2 : Nat)) face distinct
    (masked selected) (nonnegative selected)
  have pairs : sumFin (fun index => primitives.nativeAffineReference selected (face index 0) +
      primitives.nativeAffineReference selected (face index 1)) =
      sumFin (fun index => sumFin (fun half => masked selected (face index half))) :=
    sumFin_congr (fun index =>
      (congrArg₂ (· + ·) (select index 0).symm (select index 1).symm).trans
        (twoHalves (fun half => masked selected (face index half))).symm)
  have floor := primitives.footprint_affine_reference_lower selected coarseCoordinates row sheet extra depthRead
    footprint (normSq reading / 4)
      (Rat.Fraction.Order.Field.div_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)) paid
  exact ((congrArg (fun area => (normSq reading / 4 / 256) * area) mass).symm.le.trans
    (floor.trans (pairs.trans_le bounded))).trans
      (entry_le_sumFin (fun cell => sumFin (masked cell))
        (fun cell => weight_sum_nonnegative _ (nonnegative cell)) selected)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
