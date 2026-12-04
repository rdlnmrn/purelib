module

public import Purelib.Examples.Geometry.Sphere.StellarMesh
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Faces
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric.Admission
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric.Curvature
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.Crossing.Chain

/-! # Reuse the compact metric admission on the original sphere face mesh -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Curvature)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface (SquareCell)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Mesh Triangle)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Surface.Triangulation

variable {vertices faces : Nat}

/-- Check membership in the original triangle through its retained barycentric coordinates. -/
private def triangleMembership (triangle : Triangle) (point : Point Rational) :
    Decidable (triangle.Contains point) :=
  match LiesOnTriangle.decideMembership point triangle.first triangle.second triangle.third with
  | .inside evidence => .isTrue evidence.contains
  | .outside excluded => .isFalse excluded

/-- All three vertices of the generated face lie in the original source triangle. -/
private def VerticesIn (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (face : Fin region.triangles.faces.length) : Prop :=
  let generated := region.triangles.faces[face.val]'face.isLt
  triangle.Contains (Chain.point generated.first) ∧
    triangle.Contains (Chain.point generated.second) ∧ triangle.Contains (Chain.point generated.third)

/-- Original barycentric point classification checks all three generated vertices. -/
private instance verticesDecidable (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (face : Fin region.triangles.faces.length) : Decidable (VerticesIn triangle region face) := by
  unfold VerticesIn
  let := triangleMembership triangle
  infer_instance

/-- Restrict checked source-triangle admission to each actual generated physical square image. -/
private def restrict (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (valid : ∀ face, VerticesIn triangle region face) {metric : Field}
    (admitted : metric.Admission triangle.Contains)
    (cell : SquareCell region.triangles) : metric.Admission (region.surface.squareImage cell) :=
  let use {read : Point Rational → Rational} (floor : Field.FloorOn triangle.Contains read) :
      Field.FloorOn (region.surface.squareImage cell) read :=
    ⟨floor.val, floor.property.1, fun point inside => by
      let hit := valid cell.1
      obtain ⟨native, unit, readback⟩ := inside
      have actual := (region.surface.squareImages cell (Triangles.Surface.mem_squareCells _ _) native unit).2
      exact floor.property.2 point (readback ▸ actual.trans hit.1 hit.2.1 hit.2.2)⟩
  ⟨use admitted.xxDenominator, use admitted.xyDenominator, use admitted.yyDenominator,
    use admitted.first, use admitted.determinant⟩

/-- Read the compact metric's exact retained admission on the selected original mesh face. -/
private def faceAdmission (mesh : Mesh Octahedron.owner charts vertices faces) (face : Fin faces) :
    (charts.observed (mesh.source face)).Admission (mesh.triangles face).Contains := by
  rw [metric_readback]
  let source := mesh.source face
  let quarter := Cells.quadrant source
  let original := Sector.Triangle.compactMetricAdmission quarter
  let use {read : Point Rational → Rational} (floor : Field.FloorOn (Sector.Triangle.Contains quarter) read) :
      Field.FloorOn (mesh.triangles face).Contains read :=
    ⟨floor.val, floor.property.1, fun point inside => floor.property.2 point
      (parameter_mem source point (mesh.contained face point inside))⟩
  exact ⟨use original.xxDenominator, use original.xyDenominator, use original.yyDenominator,
    use original.first, use original.determinant⟩

/-- The original selected sphere field has Gaussian curvature one on its admitted domain. -/
private def faceGaussian (mesh : Mesh Octahedron.owner charts vertices faces) (face : Fin faces) :
    Curvature.ConstantGaussian (charts.observed (mesh.source face)) := by
  rw [metric_readback]
  refine ⟨1, ?_⟩
  intro _ _ original point admitted
  exact Sector.Triangle.compactMetric_gaussian_one_of_admitted (Cells.quadrant (mesh.source face))
    original point admitted

/-- Prepare the original sphere face's polygon using its certified compact field.

The selected generated faces are checked against the original chart
triangle by their actual vertices. If that cover is unresolved, the
default bounded metric check uses the same so far accepted geometry.
-/
@[noinline] public def prepareFacePeriod (mesh : Mesh Octahedron.owner charts vertices faces)
    (depth : Nat) (face : Fin faces) : mesh.FacePeriodResult depth face :=
  let triangle := mesh.triangles face
  let field := charts.observed (mesh.source face)
  Region.prepareLoopsPeriodUsing triangle.boundaryLoop field depth fun region =>
    match Check.check (VerticesIn triangle region) with
    | .invalid _ _ => region.preparePeriod field depth
    | .valid covers => region.preparePeriodOfAdmissions field depth
      (restrict triangle region covers (faceAdmission mesh face)) (some (faceGaussian mesh face))

/-- Materialize one original selected compact-field preparation per retained mesh face. -/
@[noinline] public def prepareFaces (mesh : Mesh Octahedron.owner charts vertices faces)
    (depth : Nat) : mesh.FacePeriodPreparation depth :=
  mesh.prepareFacePeriodsUsing depth (prepareFacePeriod mesh depth)

end Purelib.Examples.Geometry.Sphere.StellarMesh
