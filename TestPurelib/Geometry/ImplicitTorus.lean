module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Simplex
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Simplex
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex.Fiber.Clock
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex.Fiber.Clock
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
meta import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Torus.QuarterCharts.Curvature
import Purelib.Geometry.Space.Torus.TriangleCharts.Seams
meta import Purelib.Geometry.Space.Torus.QuarterCharts.Curvature
meta import Purelib.Geometry.Space.Torus.TriangleCharts.Seams
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Signed curvature on the original sewn ring torus -/

namespace TestPurelib.Geometry.ImplicitTorus

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Torus
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Geometry.Surfaces.Implicit
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Choose the regular ring torus with major radius two and minor radius one. -/
private def radii : Radii := ⟨2, 1, by decide +kernel, by decide +kernel⟩

/-- The exact original sewn atlas independently counts zero and retains both signs of curvature. -/
private def readsOriginalTorus : Bool :=
  match Grid.preparation with
  | .surface surface =>
    let chartObservation (face : Fin 32) := QuarterCharts.signedArea (TriangleCharts.quarters face) ⟨1 / 2, 1 / 2⟩
    let mesh := TriangleCharts.mesh radii chartObservation surface
    let tag : Point Rational := ⟨1 / 2, 1 / 2⟩
    let outer := TriangleCharts.locateMesh radii mesh (QuarterCharts.position radii (.first, .first) tag)
    let inner := TriangleCharts.locateMesh radii mesh (QuarterCharts.position radii (.first, .third) tag)
    let observed := QuarterCharts.observe (QuarterPeriod.Quadrature.build 1) (QuarterPeriod.Quadrature.build 1)
    match observed.readings with
    | (positive :: _ :: negative :: _) :: _ =>
      decide (mesh.owner.eulerCharacteristic = 0 ∧ mesh.owner.internalEdges.length = 48 ∧
        mesh.owner.boundary.length = 0 ∧ 0 < chartObservation outer.1 ∧ chartObservation inner.1 < 0 ∧
        0 < positive ∧ negative < 0 ∧ positive + negative = 0 ∧ observed.fullTurnReading = 0)
    | _ => false
  | _ => false

/-- This box crosses the outer side of the original torus away from the coordinate planes. -/
private def outerCrossing : Box :=
  ⟨fun axis => if axis = 0 then ⟨11 / 4, 13 / 4, by decide +kernel⟩
    else if axis = 1 then ⟨1 / 2, 1, by decide +kernel⟩
    else ⟨-1 / 8, 1 / 8, by decide +kernel⟩⟩

/-- The original quartic resolves only after simplex refinement and retains a smaller budget's stop. -/
private def resolvesQuarticSection : Bool :=
  let partition : outerCrossing.Partition := .leaf outerCrossing
  let leaf : Fin partition.leaves.length := ⟨0, by decide +kernel⟩
  let original := SectionVolume.inspect (equation radii) partition
  let limited := SectionVolume.refineWithSimplex original 64
  let refined := SectionVolume.refineWithSimplex original 4096
  match original.verify, limited.sections.verify, refined.sections.verify with
  | .invalid _ _, .invalid _ _, .valid _ =>
    let indices := List.ofFn fun index : Fin 6 => index
    let accepted := indices.countP fun index =>
      match (refined.attempts.get leaf).get index with
      | .prepared _ (.expanded _ (.accepted saved)) => saved.candidate.rows.length == 35
      | _ => false
    let exhausted := indices.countP fun index =>
      match (limited.attempts.get leaf).get index with
      | .prepared _ (.limited limit) =>
        decide (64 < limit.count ∧
          limit.count * 4 ^ limit.remaining = FaceValueRange.Simplex.contributionCount (equation radii))
      | _ => false
    accepted == 3 && exhausted == 3
  | _, _, _ => false

/-- The original coarse torus cell includes a fiber whose value first decreases. -/
private def nonmonotoneCrossing : Box :=
  ⟨fun axis => if axis = 2 then ⟨-1 / 2, 1 / 2, by decide +kernel⟩
    else ⟨-7 / 4, -3 / 4, by decide +kernel⟩⟩

/-- The ordinary simplex preparation admits the original nonmonotone torus crossing. -/
private def bracketsNonmonotoneTorus : Bool :=
  let quartic := equation radii
  let index : Fin 6 := 1
  match TetrahedronInspection.inspect quartic nonmonotoneCrossing index with
  | .mixed readings direct =>
    let original := TetrahedronInspection.Inspection.mixed readings direct
    let preparation := original.refineWithSimplex 4096
    match preparation with
    | .grouped _ attempt negative positive _ saved (.accepted pivot _ checked) _ =>
      if seeds : readings.label 1 = false ∧ readings.label 3 = true then
        let fiber := TetraFiber.ofEdge 1 3 seeds.1 seeds.2
        let faces := attempt.faceSignsOfRanges negative positive
        let initial := FaceValueRange.Simplex.RowSigned.bracket (saved := saved) (pivot := pivot) checked fiber faces
        let refined := Bracket.latest (initial.refine 5)
        let originalValue := fiber.restrict (nonmonotoneCrossing.tetrahedronVertices index) (spatialEval quartic)
        decide (¬ original.Resolved ∧ preparation.result.Resolved ∧ direct.slope.lower ≤ 0 ∧ pivot.val = 3 ∧
          originalValue (1 / 8) = -11271 / 1024 ∧ originalValue (1 / 8) < originalValue 0 ∧
          initial.lowerValue = -687 / 64 ∧ initial.upperValue = 73 / 64 ∧
          refined.interval.lower = 15 / 16 ∧ refined.lowerValue = -1287 / 16384 ∧
          refined.interval.upper = 31 / 32 ∧ refined.upperValue = 138705 / 262144)
      else false
    | _ => false
  | _ => false

#guard readsOriginalTorus
#guard resolvesQuarticSection
#guard bracketsNonmonotoneTorus

end TestPurelib.Geometry.ImplicitTorus
