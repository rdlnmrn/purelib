module

public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
public import Purelib.Geometry.Rational.Affine.Triangle.Interior.Box
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent

/-! # Protected neighborhoods of all original fixed ordinary probes -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft_inside upperRight_inside)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian (NonzeroEvaluation)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Purelib.Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh} {count : Nat}

/-- The original strict simplex square at one retained fixed probe and original physical sheet. -/
@[expose] public def Footprint (queries : ProbeQueries mesh coordinates count)
    (cap : Rational) (probe : Fin count) (sheet : Fin degree.value) : Type :=
  let index := encode mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩
  let face := mesh.triangulation.faces index
  let point := mesh.vertices.coordinate
  Triangle.Interior.BoxPreparation (point face.first) (point face.second) (point face.third)
    ((queries.get probe sheet).input.sample 0) cap

/-- Prepare one protected square using the actual retained query's two native simplex clocks.

The original first-row face on this sheet supplies its determinant and
all three directed sides. Its saved query supplies the center used by the
original strict triangle box constructor.
-/
public def prepareFootprint (queries : ProbeQueries mesh coordinates count)
    (cap : Rational) (capPositive : 0 < cap) (probe : Fin count) (sheet : Fin degree.value) :
    queries.Footprint cap probe sheet := by
  let position : FaceIndex coordinates := ⟨firstRow mesh coordinates, sheet, 0⟩
  let index := encode mesh coordinates position
  let face := mesh.triangulation.faces index
  let first := mesh.vertices.coordinate face.first
  let second := mesh.vertices.coordinate face.second
  let third := mesh.vertices.coordinate face.third
  let query := queries.get probe sheet
  let center := query.input.sample 0
  let parameter := (NonzeroEvaluation.unitPoint count probe).re
  have orientation : 0 < Triangle.determinant first second third := by
    have area := mesh.triangle_positive index
    have multiplied := Rat.Fraction.Order.Arithmetic.mul_pos_direct area (by decide : (0 : Rational) < 2)
    have scalar : mesh.vertices.triangleArea face * 2 = Triangle.determinant first second third := by
      change (_ / 2) * 2 = _
      exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    exact multiplied.trans_eq scalar
  have inputPoint : center = Faces.point mesh.vertices (coordinates.leaf mesh position.1).2
      sheet 0 (1 / 2) (probeClock probe) := query.input_sample 0
  have facePoint := congrArg (fun face : OrientedTriangle mesh.vertices.count =>
    Triangle.point (mesh.vertices.coordinate face.first) (mesh.vertices.coordinate face.second)
      (mesh.vertices.coordinate face.third) (1 / 2) (probeClock probe)) (face_encode mesh coordinates position)
  have simplex : Triangle.point first second third (1 / 2) (probeClock probe) = center :=
    facePoint.trans inputPoint.symm
  have affine := (Triangle.Interior.point_eq first second third parameter).trans simplex
  have unit := NonzeroEvaluation.unitPoint_bounds count probe
  have sides := Triangle.Interior.strict first second third orientation ⟨unit.1, unit.2.le⟩
  have strict : 0 < Triangle.determinant first second center ∧
      0 < Triangle.determinant second third center ∧ 0 < Triangle.determinant third first center :=
    ⟨sides.1.trans_eq (congrArg (Triangle.determinant first second) affine),
      sides.2.1.trans_eq (congrArg (Triangle.determinant second third) affine),
      sides.2.2.trans_eq (congrArg (Triangle.determinant third first) affine)⟩
  exact Triangle.Interior.prepareBox first second third center cap capPositive orientation strict

/-- The finite family of protected squares indexed by the original probe and sheet coordinates. -/
public abbrev Footprints (queries : ProbeQueries mesh coordinates count) (cap : Rational) :=
  DependentVector fun probe : Fin count => DependentVector fun sheet : Fin degree.value =>
    queries.Footprint cap probe sheet

/-- Prepare every original probe square before choosing any differential coefficients. -/
public def prepareFootprints (queries : ProbeQueries mesh coordinates count)
    (cap : Rational) (capPositive : 0 < cap) : queries.Footprints cap :=
  DependentVector.ofFn fun probe => DependentVector.ofFn (queries.prepareFootprint cap capPositive probe)

namespace Footprint

/-- Every point of the protected square stays in the original first proper leaf. -/
public theorem inside_leaf {queries : ProbeQueries mesh coordinates count} {cap : Rational}
    {probe : Fin count} {sheet : Fin degree.value} (footprint : queries.Footprint cap probe sheet)
    {point : Canonical} (inside : footprint.2.val.Contains point) :
    (coordinates.leaf mesh (firstRow mesh coordinates)).1.val.Contains point := by
  let position : FaceIndex coordinates := ⟨firstRow mesh coordinates, sheet, 0⟩
  have triangleEq := face_encode mesh coordinates position
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := (footprint.2.property.2.2.2 point inside).2
  have pointEq := congrArg (fun face : OrientedTriangle mesh.vertices.count =>
    Triangle.point (mesh.vertices.coordinate face.first) (mesh.vertices.coordinate face.second)
      (mesh.vertices.coordinate face.third) outer inner) triangleEq
  have included := Faces.point_inside mesh.vertices (coordinates.leaf mesh position.1).2
    sheet 0 outerUnit innerUnit
  exact (pointEq.symm.trans same) ▸ included

/-- The whole saved square therefore refines the exact original first ordinary leaf. -/
public theorem refines_leaf {queries : ProbeQueries mesh coordinates count} {cap : Rational}
    {probe : Fin count} {sheet : Fin degree.value} (footprint : queries.Footprint cap probe sheet) :
    footprint.2.val.Refines (coordinates.leaf mesh (firstRow mesh coordinates)).1.val := by
  have lower := footprint.inside_leaf (lowerLeft_inside footprint.2.val)
  have upper := footprint.inside_leaf (upperRight_inside footprint.2.val)
  exact ⟨lower.1, upper.2.1, lower.2.2.1, upper.2.2.2⟩

end Footprint
end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries
