module

public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Segment
public import Purelib.Geometry.Rational.Affine.Triangle.Interior
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Geometry.Rational.Affine

/-!
# Nonzero polynomial probes on retained ordinary mesh faces

The first saved leaf, original zero sheet and first triangle half provide
one positive face without geometric search. Its fixed strict interior
segment retains rational probe indices. Point queries consume that same
leaf inverse bank and original CoordinateSamples construction.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian (NonzeroEvaluation)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- Read the first original saved leaf using its original positive dyadic leaf count. -/
@[expose] def firstRow (mesh : Mesh budget) (coordinates : Coordinates mesh) : Fin coordinates.count :=
  ⟨0, (coordinates.count_eq.trans mesh.leafCount).symm ▸ Nat.pow_pos (by decide : 0 < 4)⟩

/-- The first retained leaf, original zero sheet and first half give one actual source face position. -/
@[expose] def firstPosition (mesh : Mesh budget) (coordinates : Coordinates mesh) : FaceIndex coordinates :=
  ⟨firstRow mesh coordinates, ⟨0, degree.positive⟩, 0⟩

/-- Read the actual bounded triangle index of that saved face without a leaf search. -/
@[expose] def firstIndex (mesh : Mesh budget) (coordinates : Coordinates mesh) : Fin mesh.triangles.length :=
  encode mesh coordinates (firstPosition mesh coordinates)

/-- Read the same stored original triangle at the selected source index. -/
@[expose] def firstTriangle (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    OrientedTriangle mesh.vertices.count := mesh.triangulation.faces (firstIndex mesh coordinates)

/-- The selected original face has strictly positive determinant on the same saved coordinate bank. -/
theorem firstTriangle_positive (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    0 < Affine.Triangle.determinant (mesh.vertices.coordinate (firstTriangle mesh coordinates).first)
      (mesh.vertices.coordinate (firstTriangle mesh coordinates).second)
      (mesh.vertices.coordinate (firstTriangle mesh coordinates).third) := by
  let triangle := firstTriangle mesh coordinates
  have areaPositive := mesh.triangle_positive (firstIndex mesh coordinates)
  have scalar : mesh.vertices.triangleArea triangle * 2 =
      Affine.Triangle.determinant (mesh.vertices.coordinate triangle.first)
        (mesh.vertices.coordinate triangle.second) (mesh.vertices.coordinate triangle.third) := by
    change (_ / 2) * 2 = _
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  exact (Fraction.Order.Arithmetic.mul_pos_direct areaPositive
    (by decide : (0 : Fraction.Rational) < 2)).trans_eq scalar

/-- The fixed interior origin reads only the same selected triangle's three retained coordinates. -/
@[expose] def probeOrigin (mesh : Mesh budget) (coordinates : Coordinates mesh) : Canonical :=
  let triangle := firstTriangle mesh coordinates
  Triangle.Interior.origin (mesh.vertices.coordinate triangle.first)
    (mesh.vertices.coordinate triangle.second) (mesh.vertices.coordinate triangle.third)

/-- The fixed nonconstant direction reads the same selected second and third coordinates. -/
@[expose] def probeDirection (mesh : Mesh budget) (coordinates : Coordinates mesh) : Canonical :=
  let triangle := firstTriangle mesh coordinates
  Triangle.Interior.direction (mesh.vertices.coordinate triangle.second)
    (mesh.vertices.coordinate triangle.third)

/-- Positivity of the actual saved face makes its fixed probe direction nonzero. -/
theorem probeDirection_nonzero (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    probeDirection mesh coordinates ≠ 0 :=
  Triangle.Interior.direction_nonzero _ _ _ (firstTriangle_positive mesh coordinates)

/-- Select an original-polynomial nonzero point strictly inside an automatically selected retained ordinary face.

Only the same mesh and inverse-bank values are consumed. The existing
bounded affine probe scan retains its actual parameter index; no mesh,
coordinate fibre, inverse family or substituted polynomial is constructed.
-/
def findEvaluation (mesh : Mesh budget) (coordinates : Coordinates mesh) (target : CoefficientPolynomial)
    (nonzero : target.isZero = false) :
    NonzeroEvaluation.SegmentEvaluation target (probeOrigin mesh coordinates) (probeDirection mesh coordinates) :=
  let triangle := firstTriangle mesh coordinates
  let origin := Triangle.Interior.origin (mesh.vertices.coordinate triangle.first)
    (mesh.vertices.coordinate triangle.second) (mesh.vertices.coordinate triangle.third)
  let direction := Triangle.Interior.direction (mesh.vertices.coordinate triangle.second)
    (mesh.vertices.coordinate triangle.third)
  NonzeroEvaluation.findSegmentEvaluation target origin direction (probeDirection_nonzero mesh coordinates) nonzero

/-- The retained selected point has all three strict side readings on its identical actual source face. -/
theorem evaluation_strict (mesh : Mesh budget) (coordinates : Coordinates mesh) {target : CoefficientPolynomial}
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    let triangle := firstTriangle mesh coordinates
    0 < Affine.Triangle.determinant (mesh.vertices.coordinate triangle.first)
      (mesh.vertices.coordinate triangle.second) selected.evaluation.point ∧
    0 < Affine.Triangle.determinant (mesh.vertices.coordinate triangle.second)
      (mesh.vertices.coordinate triangle.third) selected.evaluation.point ∧
    0 < Affine.Triangle.determinant (mesh.vertices.coordinate triangle.third)
      (mesh.vertices.coordinate triangle.first) selected.evaluation.point := by
  have unit := selected.parameter_bounds
  have strict := Triangle.Interior.strict _ _ _ (firstTriangle_positive mesh coordinates) ⟨unit.1, unit.2.le⟩
  let triangle := firstTriangle mesh coordinates
  have firstEq := congrArg (Affine.Triangle.determinant (mesh.vertices.coordinate triangle.first)
    (mesh.vertices.coordinate triangle.second)) selected.point_eq
  have middleEq := congrArg (Affine.Triangle.determinant (mesh.vertices.coordinate triangle.second)
    (mesh.vertices.coordinate triangle.third)) selected.point_eq
  have lastEq := congrArg (Affine.Triangle.determinant (mesh.vertices.coordinate triangle.third)
    (mesh.vertices.coordinate triangle.first)) selected.point_eq
  exact ⟨strict.1.trans_eq firstEq.symm, strict.2.1.trans_eq middleEq.symm,
    strict.2.2.trans_eq lastEq.symm⟩

/-- The original saved point is the same original face at explicit strict simplex clocks. -/
theorem evaluation_point (mesh : Mesh budget) (coordinates : Coordinates mesh) {target : CoefficientPolynomial}
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    selected.evaluation.point = Faces.point mesh.vertices (leaf mesh coordinates (firstRow mesh coordinates)).2
      ⟨0, degree.positive⟩ 0 (1 / 2) (Triangle.Interior.clock selected.parameter) := by
  let position := firstPosition mesh coordinates
  have face := face_encode mesh coordinates position
  have reading := congrArg (fun triangle : OrientedTriangle mesh.vertices.count =>
    Affine.Triangle.point (mesh.vertices.coordinate triangle.first) (mesh.vertices.coordinate triangle.second)
      (mesh.vertices.coordinate triangle.third) (1 / 2) (Triangle.Interior.clock selected.parameter)) face
  exact selected.point_eq.trans ((Triangle.Interior.point_eq _ _ _ selected.parameter).trans reading)

/-- The selected saved point stays in that same retained proper leaf box. -/
theorem evaluation_inside (mesh : Mesh budget) (coordinates : Coordinates mesh) {target : CoefficientPolynomial}
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    (leaf mesh coordinates (firstRow mesh coordinates)).1.val.Contains selected.evaluation.point := by
  have unit := selected.parameter_bounds
  have clocks := Triangle.Interior.clock_bounds ⟨unit.1, unit.2.le⟩
  have inside := Faces.point_inside mesh.vertices (leaf mesh coordinates (firstRow mesh coordinates)).2
    ⟨0, degree.positive⟩ 0 (outer := 1 / 2) (inner := Triangle.Interior.clock selected.parameter)
    (by decide)
    ⟨clocks.1.le, clocks.2.le⟩
  exact (evaluation_point mesh coordinates selected).symm ▸ inside

/-- The same selected saved point also retains the original full-cell polynomial's closed-box clearance. -/
theorem defining_eval_nonzero (mesh : Mesh budget) (coordinates : Coordinates mesh) {target : CoefficientPolynomial}
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    polynomial.eval selected.evaluation.point ≠ 0 :=
  clearance.eval_ne_zero (budget.leaf_contains (leaf mesh coordinates (firstRow mesh coordinates)).1.property
    (evaluation_inside mesh coordinates selected))

/-- Prepare the selected rational point from the identical saved leaf inverse bank and original source frame.

The original probe index supplies the inner clock directly. One original
prepareAt operation retains its complete Coordinate, family and geometric
output; no value-to-index search or independent sheet family is introduced.
-/
def prepareEvaluation (budget : Budget cell clearance degree) (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (target : CoefficientPolynomial) (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    QueryAt budget mesh coordinates (firstPosition mesh coordinates)
      (1 / 2) (Triangle.Interior.clock selected.parameter)
      (by decide)
      (let clocks := Triangle.Interior.clock_bounds
        ⟨selected.parameter_bounds.1, selected.parameter_bounds.2.le⟩
       ⟨clocks.1.le, clocks.2.le⟩) :=
  prepareAt budget mesh coordinates (firstPosition mesh coordinates)
    (1 / 2) (Triangle.Interior.clock selected.parameter) (by decide)
    (let clocks := Triangle.Interior.clock_bounds
      ⟨selected.parameter_bounds.1, selected.parameter_bounds.2.le⟩
     ⟨clocks.1.le, clocks.2.le⟩)

/-- All original sheet queries at one same saved affine probe and one same retained leaf inverse bank.

Every entry retains its complete original QueryAt tuple. The original
sheet Fin labels and first triangle half are unchanged; the common base
point is identified by scalar face-coordinate laws, not by owner casts.
-/
@[expose] def Evaluations (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (target : CoefficientPolynomial)
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) : Type 2 :=
  DependentVector fun sheet : Fin degree.value =>
    QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩
      (1 / 2) (Triangle.Interior.clock selected.parameter)
      (by decide)
      (let clocks := Triangle.Interior.clock_bounds
        ⟨selected.parameter_bounds.1, selected.parameter_bounds.2.le⟩
       ⟨clocks.1.le, clocks.2.le⟩)

/-- Materialize every original sheet query once at the same selected rational point.

The saved leaf row, rational clock and its unit proof are bound before the
entry callback. Every entry consumes the same supplied mesh and inverse
bank through the original prepareAt, without new isolation or preparation.
-/
def prepareEvaluations (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (target : CoefficientPolynomial)
    (selected : NonzeroEvaluation.SegmentEvaluation target
      (probeOrigin mesh coordinates) (probeDirection mesh coordinates)) :
    Evaluations budget mesh coordinates target selected :=
  let row := firstRow mesh coordinates
  let inner := Triangle.Interior.clock selected.parameter
  let clocks := Triangle.Interior.clock_bounds
    ⟨selected.parameter_bounds.1, selected.parameter_bounds.2.le⟩
  let innerUnit := And.intro clocks.1.le clocks.2.le
  DependentVector.ofFn (size := degree.value) (fun sheet : Fin degree.value =>
    prepareAt budget mesh coordinates ⟨row, sheet, 0⟩ (1 / 2) inner (by decide) innerUnit)

namespace Evaluations

variable {mesh : Mesh budget} {coordinates : Coordinates mesh} {target : CoefficientPolynomial}
  {selected : NonzeroEvaluation.SegmentEvaluation target
    (probeOrigin mesh coordinates) (probeDirection mesh coordinates)}

/-- Read the same stored original sheet query without another inverse query or point preparation. -/
@[expose] def get (queries : Evaluations budget mesh coordinates target selected) (sheet : Fin degree.value) :
    QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩
      (1 / 2) (Triangle.Interior.clock selected.parameter)
      (by decide)
      (let clocks := Triangle.Interior.clock_bounds
        ⟨selected.parameter_bounds.1, selected.parameter_bounds.2.le⟩
       ⟨clocks.1.le, clocks.2.le⟩) := DependentVector.get queries sheet

/-- Every actual saved sheet query has the identical selected base input at every stage. -/
theorem input_sample (queries : Evaluations budget mesh coordinates target selected)
    (sheet : Fin degree.value) (stage : Nat) : (get queries sheet).input.sample stage = selected.evaluation.point := by
  have sample := QueryAt.input_sample (get queries sheet) stage
  have samePoint := Faces.point_sheet_independent mesh.vertices
    (leaf mesh coordinates (firstRow mesh coordinates)).2 sheet ⟨0, degree.positive⟩ 0
    (1 / 2) (Triangle.Interior.clock selected.parameter)
  exact sample.trans (samePoint.trans (evaluation_point mesh coordinates selected).symm)

end Evaluations

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
