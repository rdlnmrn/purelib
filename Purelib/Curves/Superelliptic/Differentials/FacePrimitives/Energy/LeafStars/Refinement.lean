module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.Stars
import Purelib.Geometry.Triangles.BoxRefinement.StrictInsertion
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Energy.AffineTriangle.StarSubdivision
import Purelib.Tactic.Ring

/-!
# The original positive leaf triangle as a covering refinement

The east, north and center vertices of the paid triangle enter the three
strict star positions. One cyclic presentation places the inner triangle
in the original center, east, north order without adding a face.
-/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
namespace CanonicalPrimitive.LeafTriangle

open Purelib.Data
open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Triangle.Right
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

variable {polynomial : CoefficientPolynomial} {whole localBox : Box}
  {primitive : DensePrimitive polynomial whole} {center reading : Canonical} {radius epsilon : Rat.Fraction.Rational}

/-- Realize the original seven signed faces by the three strict stars at the actual paid triangle vertices. -/
public def prepareStarRefinement (saved : LeafTriangle primitive localBox center radius epsilon reading)
    (first second third : Canonical)
    (inside : NestedStarInterior first second third center saved.2.values.east saved.2.values.north) :
    Refinement ⟨first, second, third⟩ (saved.starFaces first second third) :=
  let east := saved.2.values.east
  let north := saved.2.values.north
  let parent : CoordinateTriangle := ⟨first, second, third⟩
  let bottom : CoordinateTriangle := ⟨first, second, east⟩
  let right : CoordinateTriangle := ⟨second, third, east⟩
  let diagonalChild : CoordinateTriangle := ⟨third, first, east⟩
  let diagonal : CoordinateTriangle := ⟨third, first, north⟩
  let centerChild : CoordinateTriangle := ⟨first, east, north⟩
  let far : CoordinateTriangle := ⟨east, third, north⟩
  let lower : CoordinateTriangle := ⟨first, east, center⟩
  let inner : CoordinateTriangle := ⟨east, north, center⟩
  let upper : CoordinateTriangle := ⟨north, first, center⟩
  let insideEast := Insertion.strictPoint parent east inside.1.1 inside.1.2.1 inside.1.2.2
  let insideNorth := Insertion.strictPoint diagonalChild north inside.2.1.1 inside.2.1.2.1 inside.2.1.2.2
  let insideCenter := Insertion.strictPoint centerChild center inside.2.2.1 inside.2.2.2.1 inside.2.2.2.2
  let firstStar : Refinement parent [bottom, right, diagonalChild] :=
    .insert [] [] parent east (.interior insideEast.val insideEast.property) .original
  let secondStar : Refinement parent [bottom, right, diagonal, centerChild, far] :=
    .insert [bottom, right] [] diagonalChild north (.interior insideNorth.val insideNorth.property) firstStar
  let thirdStar : Refinement parent [bottom, right, diagonal, lower, inner, upper, far] :=
    .insert [bottom, right, diagonal] [far] centerChild center (.interior insideCenter.val insideCenter.property)
      secondStar
  .cyclic [bottom, right, diagonal, lower] [upper, far] east north center inner ⟨center, east, north⟩
    (.inl rfl) (.inr (.inr rfl)) thirdStar

/-- Energy of an indexed star face reads the three original coordinate values in their signed order. -/
private theorem starFace_energy
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (values : Fin mesh.vertices.length → PrimitivePoint)
    (reads : ∀ vertex, values vertex = Polygon.energyPrimitivePoint (primitive.value.eval (mesh.coordinate vertex)))
    (face : Fin (saved.starFaces first second third).length) :
    AffineTriangle.triangleEnergy values (mesh.triangulation.faces face) =
      let triangle := (saved.starFaces first second third)[face.val]'face.isLt
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (primitive.value.eval triangle.first))
        (Polygon.energyPrimitivePoint (primitive.value.eval triangle.second))
        (Polygon.energyPrimitivePoint (primitive.value.eval triangle.third)) := by
  let indexed := mesh.triangulation.faces face
  let sample := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
  obtain ⟨firstRead, secondRead, thirdRead⟩ := mesh.face_coordinates face
  have firstValue := (reads indexed.first).trans (congrArg sample firstRead)
  have secondValue := (reads indexed.second).trans (congrArg sample secondRead)
  have thirdValue := (reads indexed.third).trans (congrArg sample thirdRead)
  exact (congrArg (fun value => AffineTriangle.primitiveTriangleEnergy value (values indexed.second)
    (values indexed.third)) firstValue).trans
    (congrArg₂ (AffineTriangle.primitiveTriangleEnergy _) secondValue thirdValue)

/-- The three exact scalar readbacks recover the original primitive from the paid cache. -/
private theorem star_inner_reads
    (saved : LeafTriangle primitive localBox center radius epsilon reading) :
    primitive.value.eval center = saved.2.values.first ∧
      primitive.value.eval saved.2.values.east = saved.2.values.second ∧
        primitive.value.eval saved.2.values.north = saved.2.values.third :=
  ⟨((congrArg (fun p => p.eval center) saved.1.property.1).symm).trans saved.2.values.first_eq.symm,
    ((congrArg (fun p => p.eval saved.2.values.east) saved.1.property.1).symm).trans
      saved.2.values.second_eq.symm,
    ((congrArg (fun p => p.eval saved.2.values.north) saved.1.property.1).symm).trans
      saved.2.values.third_eq.symm⟩

/-- The actual indexed central face of the seven-star refinement has the paid strictly positive energy. -/
public theorem starMesh_inner_energy_positive
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (values : Fin mesh.vertices.length → PrimitivePoint)
    (reads : ∀ vertex, values vertex = Polygon.energyPrimitivePoint (primitive.value.eval (mesh.coordinate vertex))) :
    0 < AffineTriangle.triangleEnergy values (mesh.triangulation.faces ⟨4, show 4 < 7 from by decide⟩) := by
  have face := starFace_energy saved first second third mesh values reads ⟨4, show 4 < 7 from by decide⟩
  change _ = AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (primitive.value.eval center))
    (Polygon.energyPrimitivePoint (primitive.value.eval saved.2.values.east))
    (Polygon.energyPrimitivePoint (primitive.value.eval saved.2.values.north)) at face
  obtain ⟨centerRead, eastRead, northRead⟩ := star_inner_reads saved
  rw [face, centerRead, eastRead, northRead]
  exact saved.2.energy_positive

/-- The original signed face is the sum of the bounded seven-star energy readings. -/
private theorem seven_energy_sum (first second third center east north : PrimitivePoint)
    (energy : Fin 7 → Rat.Fraction.Rational)
    (bottom : energy 0 = AffineTriangle.primitiveTriangleEnergy first second east)
    (right : energy 1 = AffineTriangle.primitiveTriangleEnergy second third east)
    (diagonal : energy 2 = AffineTriangle.primitiveTriangleEnergy third first north)
    (lower : energy 3 = AffineTriangle.primitiveTriangleEnergy first east center)
    (inner : energy 4 = AffineTriangle.primitiveTriangleEnergy center east north)
    (upper : energy 5 = AffineTriangle.primitiveTriangleEnergy north first center)
    (far : energy 6 = AffineTriangle.primitiveTriangleEnergy east third north) :
    sumFin energy = energy 4 + AffineTriangle.complementaryStarsEnergy first second third center east north ∧
      sumFin energy = AffineTriangle.primitiveTriangleEnergy first second third := by
  let complement := AffineTriangle.complementaryStarsEnergy first second third center east north
  have split : sumFin energy = energy 4 + complement := by
    rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
    change energy 0 + (energy 1 + (energy 2 + (energy 3 + (energy 4 + (energy 5 + (energy 6 + 0)))))) = _
    rw [bottom, right, diagonal, lower, upper, far]
    dsimp only [complement, AffineTriangle.complementaryStarsEnergy]
    ring1
  exact ⟨split, (split.trans (congrArg (fun value => value + complement) inner)).trans
    (AffineTriangle.primitiveTriangleEnergy_nestedStars first second third center east north).symm⟩

/-- The indexed face sum retains the paid child and each of the six original signed complementary terms.

The input readings belong to the supplied common vertex bank. The proof
uses that bank and the original signed `starFaces` orientation. The sum
also agrees with the whole original face, so substituting this refinement
leaves the face contribution unchanged.
-/
public theorem starMesh_energy_sum
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (values : Fin mesh.vertices.length → PrimitivePoint)
    (reads : ∀ vertex, values vertex = Polygon.energyPrimitivePoint (primitive.value.eval (mesh.coordinate vertex))) :
    let sample := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
    let energy := fun face => AffineTriangle.triangleEnergy values (mesh.triangulation.faces face)
    sumFin energy = energy ⟨4, show 4 < 7 from by decide⟩ +
      AffineTriangle.complementaryStarsEnergy (sample first) (sample second) (sample third)
        (sample center) (sample saved.2.values.east) (sample saved.2.values.north) ∧
      sumFin energy = AffineTriangle.primitiveTriangleEnergy (sample first) (sample second) (sample third) := by
  dsimp only
  let sample := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
  have face := starFace_energy saved first second third mesh values reads
  exact seven_energy_sum (sample first) (sample second) (sample third) (sample center)
    (sample saved.2.values.east) (sample saved.2.values.north)
    (fun face => AffineTriangle.triangleEnergy values (mesh.triangulation.faces face))
    (face ⟨0, show 0 < 7 from by decide⟩) (face ⟨1, show 1 < 7 from by decide⟩)
    (face ⟨2, show 2 < 7 from by decide⟩) (face ⟨3, show 3 < 7 from by decide⟩)
    (face ⟨4, show 4 < 7 from by decide⟩) (face ⟨5, show 5 < 7 from by decide⟩)
    (face ⟨6, show 6 < 7 from by decide⟩)

/-- Every original indexed star face has nonnegative signed coordinate area when its parent does.

The incidence readback supplies the original ordered corners and the
retained refinement supplies their nonnegative parent-area factor.
-/
public theorem starMesh_faceArea_nonnegative
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (refinement : Refinement ⟨first, second, third⟩ (saved.starFaces first second third))
    (parentNonnegative : 0 ≤ coordinateTriangleArea first second third)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (index : Fin (saved.starFaces first second third).length) :
    let face := mesh.triangulation.faces index
    0 ≤ coordinateTriangleArea (mesh.coordinate face.first) (mesh.coordinate face.second)
      (mesh.coordinate face.third) := by
  let listed := (saved.starFaces first second third)[index.val]'index.isLt
  obtain ⟨scale, scaleNonnegative, area⟩ := refinement.factor listed (List.getElem_mem index.isLt)
  obtain ⟨firstRead, secondRead, thirdRead⟩ := mesh.face_coordinates index
  let face := mesh.triangulation.faces index
  have actual : coordinateTriangleArea (mesh.coordinate face.first) (mesh.coordinate face.second)
      (mesh.coordinate face.third) = coordinateTriangleArea listed.first listed.second listed.third :=
    (congrArg (fun point => coordinateTriangleArea point (mesh.coordinate face.second)
      (mesh.coordinate face.third)) firstRead).trans
      (congrArg₂ (coordinateTriangleArea listed.first) secondRead thirdRead)
  exact (Arithmetic.mul_nonneg_direct scaleNonnegative parentNonnegative).trans_eq (actual.trans area).symm

/-- An oriented star face loses at most its original certified affine-triangle budget.

Both affine increments and their mixed error use the same signed index,
base coordinates and primitive samples as the indexed energy term.
-/
public theorem starMesh_faceEnergy_neg_budget_le
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (refinement : Refinement ⟨first, second, third⟩ (saved.starFaces first second third))
    (parentNonnegative : 0 ≤ coordinateTriangleArea first second third)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (index : Fin (saved.starFaces first second third).length)
    (values : Fin mesh.vertices.length → Canonical) (coefficient : Canonical)
    (certificate : let face := mesh.triangulation.faces index
      AffineTriangle.AffineTriangleErrorCertificate coefficient (mesh.coordinate face.first)
        (mesh.coordinate face.second) (mesh.coordinate face.third)
        (values face.first) (values face.second) (values face.third)) :
    -certificate.totalBudget ≤ AffineTriangle.triangleEnergy
      (fun vertex => Polygon.energyPrimitivePoint (values vertex)) (mesh.triangulation.faces index) := by
  let face := mesh.triangulation.faces index
  have area := saved.starMesh_faceArea_nonnegative first second third refinement parentNonnegative mesh index
  have affineNonnegative : 0 ≤ coordinateTriangleArea (mesh.coordinate face.first)
      (mesh.coordinate face.second) (mesh.coordinate face.third) * normSq coefficient :=
    Arithmetic.mul_nonneg_direct area (normSq_nonneg coefficient)
  have bounded := Arithmetic.sub_le_sub_right_direct affineNonnegative certificate.totalBudget
  exact ((show -certificate.totalBudget = 0 - certificate.totalBudget by ring1).trans_le bounded).trans
    certificate.affineEnergy_sub_totalBudget_le

/-- Split the selected summand from its actual original ordered finite rational sum. -/
private theorem isolate_sum {count : Nat} (energy : Fin count → Rat.Fraction.Rational) (selected : Fin count) :
    sumFin energy = energy selected + sumFin (fun face => if face = selected then 0 else energy face) := by
  let marked (face : Fin count) := if face = selected then energy face else 0
  let rest (face : Fin count) := if face = selected then 0 else energy face
  have both (face : Fin count) : energy face = marked face + rest face := by
    by_cases same : face = selected
    · change energy face = (if face = selected then energy face else 0) + (if face = selected then 0 else energy face)
      rw [ite_eq_left same, ite_eq_left same]
      ring1
    · change energy face = (if face = selected then energy face else 0) + (if face = selected then 0 else energy face)
      rw [ite_eq_right same, ite_eq_right same, Rat.Fraction.Field.zero_add]
  exact (sumFin_congr both).trans ((sumFin_add marked rest).trans
    (congrArg (fun value => value + sumFin rest) (sumFin_ite_eq selected energy)))

set_option cleanup.letToHave false in
/-- Bound the original leaf energy by its paid positive child less the six actual affine losses.

The contribution at each bounded face uses the same indexed corner values
and the same affine certificate. Only the positive child is excluded from
the loss sum. The original primitive at the outer corners is unchanged.
-/
public theorem starMesh_energy_lower
    (saved : LeafTriangle primitive localBox center radius epsilon reading) (first second third : Canonical)
    (refinement : Refinement ⟨first, second, third⟩ (saved.starFaces first second third))
    (parentNonnegative : 0 ≤ coordinateTriangleArea first second third)
    (mesh : CoordinateTriangulation (saved.starFaces first second third))
    (values : Fin mesh.vertices.length → Canonical)
    (reads : ∀ vertex, values vertex = primitive.value.eval (mesh.coordinate vertex))
    (coefficient : Fin (saved.starFaces first second third).length → Canonical)
    (budgets : ∀ (index : Fin (saved.starFaces first second third).length), index.val ≠ 4 →
      let face := mesh.triangulation.faces index
      AffineTriangle.AffineTriangleErrorCertificate (coefficient index) (mesh.coordinate face.first)
        (mesh.coordinate face.second) (mesh.coordinate face.third)
        (values face.first) (values face.second) (values face.third)) :
    let selected : Fin (saved.starFaces first second third).length := ⟨4, show 4 < 7 from by decide⟩
    let energy := AffineTriangle.triangleEnergy (fun vertex => Polygon.energyPrimitivePoint (values vertex))
      (mesh.triangulation.faces selected)
    let outer := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
    0 < energy ∧ energy - sumFin (fun index => if inner : index.val = 4 then 0 else (budgets index inner).totalBudget) ≤
      AffineTriangle.primitiveTriangleEnergy (outer first) (outer second) (outer third) := by
  let selected : Fin (saved.starFaces first second third).length := ⟨4, show 4 < 7 from by decide⟩
  let energy := fun face => AffineTriangle.triangleEnergy (fun vertex => Polygon.energyPrimitivePoint (values vertex))
    (mesh.triangulation.faces face)
  let loss (face : Fin (saved.starFaces first second third).length) :=
    if inner : face.val = 4 then 0 else (budgets face inner).totalBudget
  let rest := fun face => if face = selected then 0 else energy face
  have signReads : ∀ vertex, Polygon.energyPrimitivePoint (values vertex) =
      Polygon.energyPrimitivePoint (primitive.value.eval (mesh.coordinate vertex)) :=
    fun vertex => congrArg Polygon.energyPrimitivePoint (reads vertex)
  have positive := saved.starMesh_inner_energy_positive first second third mesh _ signReads
  have coarse := (saved.starMesh_energy_sum first second third mesh _ signReads).2
  have pointwise (face : Fin (saved.starFaces first second third).length) : -loss face ≤ rest face := by
    by_cases inner : face.val = 4
    · have same : face = selected := Fin.ext inner
      change -(if h : face.val = 4 then 0 else (budgets face h).totalBudget) ≤
        (if face = selected then 0 else energy face)
      rw [dite_eq_left inner, ite_eq_left same]
      exact (show -(0 : Rat.Fraction.Rational) = 0 by decide).le
    · have different : face ≠ selected := fun same => inner (congrArg Fin.val same)
      change -(if h : face.val = 4 then 0 else (budgets face h).totalBudget) ≤
        (if face = selected then 0 else energy face)
      rw [dite_eq_right inner, ite_eq_right different]
      exact saved.starMesh_faceEnergy_neg_budget_le first second third refinement parentNonnegative mesh face values
        (coefficient face) (budgets face inner)
  have lower := (sumFin_neg loss).symm.le.trans
    (Purelib.Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ pointwise)
  refine ⟨positive, ?_⟩
  calc
    energy selected - sumFin loss = energy selected + -(sumFin loss) := by ring1
    _ ≤ energy selected + sumFin rest := Arithmetic.add_le_add_direct (Basic.le_refl _) lower
    _ = sumFin energy := (isolate_sum energy selected).symm
    _ = _ := coarse

end CanonicalPrimitive.LeafTriangle
end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
