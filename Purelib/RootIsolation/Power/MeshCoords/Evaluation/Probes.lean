module

public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Bounds
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Vector.Dependent

/-! # Original sheet queries at fixed affine probe indices -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian (NonzeroEvaluation)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Purelib.Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- The native inner clock of one original bounded affine probe. -/
@[expose] public def probeClock {count : Nat} (probe : Fin count) : Rat.Fraction.Rational :=
  Triangle.Interior.clock (NonzeroEvaluation.unitPoint count probe).re

/-- The same native clock is inside the triangle's unit interval. -/
public theorem probeClock_unit {count : Nat} (probe : Fin count) : 0 ≤ probeClock probe ∧ probeClock probe ≤ 1 :=
  let unit := NonzeroEvaluation.unitPoint_bounds count probe
  let clocks := Triangle.Interior.clock_bounds ⟨unit.1, unit.2.le⟩
  ⟨clocks.1.le, clocks.2.le⟩

/-- The original probe and sheet positions index the saved original inverse queries.

The index count is supplied independently of a polynomial value. Each
original sheet uses the first saved leaf, the first triangle half and the
same probe's two native simplex clocks.
-/
@[expose] public def ProbeQueries (mesh : Mesh budget) (coordinates : Coordinates mesh) (count : Nat) : Type 3 :=
  DependentVector fun probe : Fin count =>
    DependentVector fun sheet : Fin degree.value =>
      QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩ (1 / 2) (probeClock probe)
        (by decide) (probeClock_unit probe)

/-- Materialize the original sheet query once at every fixed affine probe.

The supplied ordinary mesh and inverse bank are reused unchanged.
The first leaf and each probe's native inner clock are bound outside
the sheet callback.
-/
public def prepareProbeQueries (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (count : Nat) : ProbeQueries mesh coordinates count :=
  let row := firstRow mesh coordinates
  DependentVector.ofFn (fun probe : Fin count =>
    let clock := probeClock probe
    DependentVector.ofFn (fun sheet : Fin degree.value =>
      prepareAt budget mesh coordinates ⟨row, sheet, 0⟩ (1 / 2) clock (by decide) (probeClock_unit probe)))

namespace ProbeQueries

variable {mesh : Mesh budget} {coordinates : Coordinates mesh} {count : Nat}

/-- Read the same retained original query at its native probe and sheet indices. -/
@[expose] public def get (queries : ProbeQueries mesh coordinates count)
    (probe : Fin count) (sheet : Fin degree.value) :
    QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩ (1 / 2) (probeClock probe)
      (by decide) (probeClock_unit probe) :=
  DependentVector.get (DependentVector.get queries probe) sheet

/-- The actual original query input at every stage reads the fixed affine probe exactly. -/
public theorem input_sample (queries : ProbeQueries mesh coordinates count)
    (probe : Fin count) (sheet : Fin degree.value) (stage : Nat) :
    (queries.get probe sheet).input.sample stage =
      NonzeroEvaluation.segmentPoint (probeOrigin mesh coordinates) (probeDirection mesh coordinates) count probe := by
  let parameter := (NonzeroEvaluation.unitPoint count probe).re
  let index := firstPosition mesh coordinates
  let triangle := firstTriangle mesh coordinates
  let leaf := (coordinates.leaf mesh (firstRow mesh coordinates)).2
  have samePoint := Faces.point_sheet_independent mesh.vertices leaf sheet ⟨0, degree.positive⟩ 0
    (1 / 2) (probeClock probe)
  have face := face_encode mesh coordinates index
  have reading := congrArg (fun face : OrientedTriangle mesh.vertices.count =>
    Triangle.point (mesh.vertices.coordinate face.first) (mesh.vertices.coordinate face.second)
      (mesh.vertices.coordinate face.third) (1 / 2) (probeClock probe)) face
  have affine := Triangle.Interior.point_eq (mesh.vertices.coordinate triangle.first)
    (mesh.vertices.coordinate triangle.second) (mesh.vertices.coordinate triangle.third) parameter
  have clockRead : Triangle.Interior.clock parameter = probeClock probe := rfl
  have firstRead : mesh.triangulation.faces (encode mesh coordinates index) = triangle := rfl
  have baseRead := NonzeroEvaluation.segmentPoint_eq (probeOrigin mesh coordinates)
    (probeDirection mesh coordinates) count probe
  rw [firstRead] at reading
  rw [clockRead] at affine
  exact ((queries.get probe sheet).input_sample stage).trans
    (samePoint.trans (reading.symm.trans (affine.symm.trans baseRead.symm)))

/-- Every sample stage preserves the distinct original sheet readings of each fixed probe. -/
public theorem sheet_injective (queries : ProbeQueries mesh coordinates count) (probe : Fin count)
    (stage : Nat) : Function.Injective (fun sheet => (queries.get probe sheet).geometric.sample stage) := by
  intro first last same
  by_cases equal : first = last
  · exact equal
  · have separated := (coordinates.get mesh (firstRow mesh coordinates)).source_boxes_separated equal
    exact (separated.points_ne ((queries.get probe first).geometric_inside stage)
      ((queries.get probe last).geometric_inside stage) same).elim

end ProbeQueries
end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
