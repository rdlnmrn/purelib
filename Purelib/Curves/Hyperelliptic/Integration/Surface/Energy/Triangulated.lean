module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Content
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Integration.Energy.AffineTriangle.Box
import Purelib.Integration.Energy.Cell
import Purelib.Integration.Energy.Polygon
public import Purelib.Integration.Polynomial.ConstantComparison
public import Purelib.Integration.Program.Gaussian.Sampling.Readback
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Polygon.Stokes.Commutator.Triangulation
import Init.Core
import Init.Data.Fin.Basic
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

public import Purelib.Curves.Hyperelliptic.Integration.Surface.Energy.Boundary
import Purelib.Geometry.Triangles.SignedArea

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Geometric

open Purelib.Approximation.Rational

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Energy

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared.PreparedEnergy

open Purelib.Data.Gaussian

open Purelib.Data.Rat

open Purelib.Geometry.Rational.Box

open Purelib.Geometry.Rational.Box.Gaussian

open Purelib.Integration.Energy

open Purelib.Integration.Energy.Cell
open _root_.Purelib.Integration.Energy renaming Cell -> Cell

open Purelib.Integration.Path.Lifted

open Purelib.Integration.Polynomial

open Purelib.Integration.Polynomial.Gaussian.Path.Basic

open Purelib.Integration.Program.Gaussian.Sampling

open Purelib.LinearAlgebra.Gaussian

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Polynomial.Clearance.Box

open Purelib.Polynomial.Geometry

open Purelib.Riemann.Paths

open Purelib.Riemann.Paths.PreparedClearPathModels

open Purelib.Riemann.Topology

open Purelib.Riemann.Topology.SquareRootContinuationChain

open Purelib.RootIsolation.SquareRoot.Preparation.Bank

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Polygon.Stokes.Commutator

section
section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

/-!
# Triangulated cut-surface raw energy samples and certificates
-/

open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Riemann.Periods.PeriodMatrix (PeriodData sampledMatrix sampledMatrix_apply)

set_option genInjectivity false in
/-- One completely finite cut-surface energy sample. Faces and surface cells share an index, so every checked local
lower contribution is assigned to an actual oriented triangle. -/
structure TriangulatedRawEnergySample {genus cellCount :
  Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (coefficients : PreparedEnergySurface.GaussianVector genus)
    (sampleIndex : Nat)
    (cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients) where
  /-- The retained finite number of triangulation vertices. -/ vertexCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/ triangulation :
    Triangulation vertexCount cellCount
  /-- The retained primitive pair at each original triangulation vertex. -/ primitive : Fin vertexCount ->
    PrimitivePoint
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
    boundary_matches :
    edgeListArea primitive
        triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination coefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination coefficients
          (sampledMatrix data.bMatrix sampleIndex))
  /-- Each original cell contribution is bounded by its assigned oriented primitive triangle energy. -/
    face_energy_lower : forall face : Fin cellCount,
    Cell.contribution
        ((cells face).toEnergyCell) <=
      AffineTriangle.triangleEnergy primitive (triangulation.faces face)

constructive_injectivity TriangulatedRawEnergySample

namespace TriangulatedRawEnergySample

/-- Exact incidence cancellation identifies the sum of local triangle energies with the displayed raw A/B pairing. -/
theorem
  triangleEnergySum_eq_raw
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : TriangulatedRawEnergySample data coefficients sampleIndex
      cells) :
    FiniteSum.Fin.sumFin (fun face =>
        AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face)) =
      unnormalizedEnergyForm coefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) := by
  let aPeriods := periodCombination coefficients
    (sampledMatrix data.aMatrix sampleIndex)
  let bPeriods := periodCombination coefficients
    (sampledMatrix data.bMatrix sampleIndex)
  calc
    FiniteSum.Fin.sumFin (fun face =>
        AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face)) =
        (triangleWedgeSum sample.primitive
          sample.triangulation.faces).im / 4 := by
      unfold AffineTriangle.triangleEnergy triangleWedgeSum
      rw [sumFin_im]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      exact FiniteSum.Fin.sumFin_mul_right
        (fun face =>
          (triangleWedgeArea
            (sample.primitive (sample.triangulation.faces face).first)
            (sample.primitive (sample.triangulation.faces face).second)
            (sample.primitive
              (sample.triangulation.faces face).third)).im)
        ((4 : Fraction.Rational)⁻¹)
    _ = (edgeListArea sample.primitive
          sample.triangulation.boundary).im / 4 := by
      rw [sample.triangulation.wedgeSum_eq_boundaryArea sample.primitive]
    _ = (Polygon.energyBoundaryArea aPeriods bPeriods).im / 4 := by
      rw [sample.boundary_matches]
    _ = periodPairingEnergy aPeriods bPeriods :=
      (Polygon.periodPairingEnergy_eq_boundaryArea_im_div_four aPeriods bPeriods).symm
    _ = unnormalizedEnergyForm coefficients
          (sampledMatrix data.aMatrix sampleIndex)
          (sampledMatrix data.bMatrix sampleIndex) := rfl

/-- The global surface lower inequality is a theorem of the local face inequalities and exact finite Stokes incidence.
-/
theorem surfaceEnergy_le_raw
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : TriangulatedRawEnergySample data coefficients sampleIndex
      cells) :
    surfaceEnergy cells <=
      unnormalizedEnergyForm coefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) := by
  unfold surfaceEnergy
    cellEnergy
    energyCells
  calc
    FiniteSum.Fin.sumFin (fun face =>
        Cell.contribution
          ((cells face).toEnergyCell)) <=
        FiniteSum.Fin.sumFin (fun face =>
          AffineTriangle.triangleEnergy sample.primitive
            (sample.triangulation.faces face)) := by
      apply Order.Positivity.sumFin_mono
      exact sample.face_energy_lower
    _ = unnormalizedEnergyForm coefficients
          (sampledMatrix data.aMatrix sampleIndex)
          (sampledMatrix data.bMatrix sampleIndex) :=
      sample.triangleEnergySum_eq_raw

/-- Materialize the legacy exact decomposition only after the triangulated surface calculation has proved its global
inequality. -/
def toRawBoundaryReduction
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : TriangulatedRawEnergySample data coefficients sampleIndex
      cells) :
    RawBoundaryReduction data coefficients
      sampleIndex cells := by
  let raw := unnormalizedEnergyForm coefficients
    (sampledMatrix data.aMatrix sampleIndex)
    (sampledMatrix data.bMatrix sampleIndex)
  let localEnergy := surfaceEnergy cells
  exact
    { edgePairCount := 0
      edgePairValues := fun edge => Fin.elim0 edge
      remainder := raw - localEnergy
      remainder_nonnegative :=
        Arithmetic.sub_nonneg_direct sample.surfaceEnergy_le_raw
      raw_eq_decomposition := by
        rw [pairedBoundarySum_zero]
        unfold raw localEnergy
        ring1 }

end TriangulatedRawEnergySample

set_option genInjectivity false in
/-- Boundary-matching, affine-vertex and cell-domination laws for an affine triangulated raw-energy sample. -/
structure AffineTriangulatedRawEnergySampleLaws {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (coefficients : PreparedEnergySurface.GaussianVector genus)
    (sampleIndex : Nat)
    (cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients)
    (vertexCount : Nat) (triangulation : Triangulation vertexCount cellCount)
    (coordinate : Fin vertexCount -> Basic.Canonical)
    (primitive : Fin vertexCount -> PrimitivePoint)
    (faceCoefficient : Fin cellCount -> Basic.Canonical) : Prop where
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
  boundary_matches :
    edgeListArea primitive triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination coefficients (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination coefficients (sampledMatrix data.bMatrix sampleIndex))
  /-- The first primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_first : forall face : Fin cellCount,
    primitive (triangulation.faces face).first =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).first)
  /-- The second primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_second : forall face : Fin cellCount,
    primitive (triangulation.faces face).second =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).second)
  /-- The third primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_third : forall face : Fin cellCount,
    primitive (triangulation.faces face).third =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).third)
  /-- Each original cell area is bounded by its assigned oriented coordinate triangle area. -/
  cell_area_le_triangle : forall face : Fin cellCount,
    Content.boxContent (cells face).box <=
      coordinateTriangleArea
        (coordinate (triangulation.faces face).first)
        (coordinate (triangulation.faces face).second)
        (coordinate (triangulation.faces face).third)
  /-- Each original cell density floor is bounded by its assigned affine coefficient squared norm. -/
  cell_density_le_coefficient : forall face : Fin cellCount,
    (cells face).densityLower <= Norm.Basic.normSq (faceCoefficient face)

set_option genInjectivity false in
/-- A stronger local-analytic presentation of a triangulated raw-energy sample. Each face carries an affine coefficient
and rational coordinate triangle. Its three global primitive values are checked against that one affine primitive, while
the triangle's coordinate area and coefficient norm dominate the assigned surface cell. The face-energy inequality is
therefore derived from the exact affine Jacobian theorem above. -/
structure AffineTriangulatedRawEnergySample {genus
  cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (coefficients : PreparedEnergySurface.GaussianVector genus)
    (sampleIndex : Nat)
    (cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients) where
  /-- The retained finite number of triangulation vertices. -/
  vertexCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/
  triangulation : Triangulation vertexCount cellCount
  /-- The retained Gaussian rational coordinate of each original triangulation vertex. -/
  coordinate : Fin vertexCount -> Basic.Canonical
  /-- The retained primitive pair at each original triangulation vertex. -/
  primitive : Fin vertexCount -> PrimitivePoint
  /-- The retained constant Gaussian differential coefficient for each original face. -/
  faceCoefficient : Fin cellCount -> Basic.Canonical
  /-- Boundary-matching, affine-vertex and cell-domination laws for the affine triangulated sample. -/
  laws : AffineTriangulatedRawEnergySampleLaws data coefficients sampleIndex cells vertexCount
    triangulation coordinate primitive faceCoefficient

constructive_injectivity AffineTriangulatedRawEnergySample

namespace AffineTriangulatedRawEnergySample

/-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
theorem boundary_matches {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    edgeListArea sample.primitive sample.triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination coefficients (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination coefficients (sampledMatrix data.bMatrix sampleIndex)) :=
  sample.laws.boundary_matches

/-- The first primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_first {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    forall face : Fin cellCount,
      sample.primitive (sample.triangulation.faces face).first =
        AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
          (sample.coordinate (sample.triangulation.faces face).first) :=
  sample.laws.primitive_first

/-- The second primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_second {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    forall face : Fin cellCount,
      sample.primitive (sample.triangulation.faces face).second =
        AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
          (sample.coordinate (sample.triangulation.faces face).second) :=
  sample.laws.primitive_second

/-- The third primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_third {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    forall face : Fin cellCount,
      sample.primitive (sample.triangulation.faces face).third =
        AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
          (sample.coordinate (sample.triangulation.faces face).third) :=
  sample.laws.primitive_third

/-- Each original cell area is bounded by its assigned oriented coordinate triangle area. -/
theorem cell_area_le_triangle {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    forall face : Fin cellCount,
      Content.boxContent (cells face).box <=
        coordinateTriangleArea
          (sample.coordinate (sample.triangulation.faces face).first)
          (sample.coordinate (sample.triangulation.faces face).second)
          (sample.coordinate (sample.triangulation.faces face).third) :=
  sample.laws.cell_area_le_triangle

/-- Each original cell density floor is bounded by its assigned affine coefficient squared norm. -/
theorem cell_density_le_coefficient {genus cellCount : Nat} {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients sampleIndex cells) :
    forall face : Fin cellCount,
      (cells face).densityLower <= Norm.Basic.normSq (sample.faceCoefficient face) :=
  sample.laws.cell_density_le_coefficient

/-- Exact affine local algebra derives, rather than assumes, the energy lower bound on every oriented face. -/
theorem
  face_energy_lower
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients
      sampleIndex
      cells)
    (face : Fin cellCount) :
    Cell.contribution
        ((cells face).toEnergyCell) <=
      AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face) := by
  let triangle := sample.triangulation.faces face
  let first := sample.coordinate triangle.first
  let second := sample.coordinate triangle.second
  let third := sample.coordinate triangle.third
  let coefficient := sample.faceCoefficient face
  have areaNonnegative :
      0 <= coordinateTriangleArea first second third :=
    (Content.boxContent_nonneg (cells face).box).trans
      (sample.cell_area_le_triangle face)
  calc
    Cell.contribution
        ((cells face).toEnergyCell) =
        Content.boxContent (cells face).box *
          (cells face).densityLower := rfl
    _ <= coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient :=
      Arithmetic.mul_le_mul_direct
        (sample.cell_area_le_triangle face)
        (sample.cell_density_le_coefficient face)
        (cells face).densityLower_nonnegative areaNonnegative
    _ = AffineTriangle.primitiveTriangleEnergy
          (AffineTriangle.affineEnergyPrimitive coefficient first)
          (AffineTriangle.affineEnergyPrimitive coefficient second)
          (AffineTriangle.affineEnergyPrimitive coefficient third) :=
      (AffineTriangle.affinePrimitiveTriangleEnergy_eq coefficient first second third).symm
    _ = AffineTriangle.triangleEnergy sample.primitive
          (sample.triangulation.faces face) := by
      unfold AffineTriangle.triangleEnergy AffineTriangle.primitiveTriangleEnergy
      rw [sample.primitive_first face, sample.primitive_second face,
        sample.primitive_third face]

/-- Forget the affine sidecar only after constructing every local face lower inequality from coordinate area and
coefficient norm. -/
def
  toTriangulatedRawEnergySample
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients
      sampleIndex
      cells) :
    TriangulatedRawEnergySample data coefficients sampleIndex cells
      where
  vertexCount := sample.vertexCount
  triangulation := sample.triangulation
  primitive := sample.primitive
  boundary_matches := sample.boundary_matches
  face_energy_lower := sample.face_energy_lower

/-- Consequently the affine local model plus exact triangulation incidence proves the complete raw surface lower
theorem. -/
theorem
  surfaceEnergy_le_raw
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : AffineTriangulatedRawEnergySample data coefficients
      sampleIndex
      cells) :
    surfaceEnergy cells <=
      unnormalizedEnergyForm coefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  sample.toTriangulatedRawEnergySample.surfaceEnergy_le_raw

end AffineTriangulatedRawEnergySample

set_option genInjectivity false in
/-- Error-controlled affine triangulation. Global primitive vertices are arbitrary displayed Gaussian values. Each face
compares them with one local affine coefficient through an `AffineTriangleErrorCertificate`; a checked margin pays that
error before the exact incidence theorem is applied. -/
structure
  ErrorControlledAffineTriangulatedRawEnergySample
    {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (coefficients : PreparedEnergySurface.GaussianVector genus)
    (sampleIndex : Nat)
    (cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients) where
  /-- The retained finite number of triangulation vertices. -/ vertexCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/ triangulation :
    Triangulation vertexCount cellCount
  /-- The retained Gaussian rational coordinate of each original triangulation vertex. -/ coordinate : Fin vertexCount
    -> Basic.Canonical
  /-- The retained Gaussian primitive value at each original triangulation vertex. -/ primitiveValue : Fin vertexCount
    -> Basic.Canonical
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
    boundary_matches :
    edgeListArea
        (fun vertex => Polygon.energyPrimitivePoint (primitiveValue vertex))
        triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination coefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination coefficients
          (sampledMatrix data.bMatrix sampleIndex))
  /-- The retained constant Gaussian differential coefficient for each original face. -/ faceCoefficient : Fin cellCount
    -> Basic.Canonical
  /-- The retained comparison certificate for the three original primitive vertices and their local affine model. -/
    faceError : forall face : Fin cellCount,
    AffineTriangle.AffineTriangleErrorCertificate (faceCoefficient face)
      (coordinate (triangulation.faces face).first)
      (coordinate (triangulation.faces face).second)
      (coordinate (triangulation.faces face).third)
      (primitiveValue (triangulation.faces face).first)
      (primitiveValue (triangulation.faces face).second)
      (primitiveValue (triangulation.faces face).third)
  /-- Each original cell contribution and its retained comparison budget fit within the assigned affine triangle energy.
  -/
  cell_energy_add_error_le_affine : forall face : Fin cellCount,
    Cell.contribution ((cells face).toEnergyCell) +
        (faceError face).totalBudget <=
      coordinateTriangleArea
          (coordinate (triangulation.faces face).first)
          (coordinate (triangulation.faces face).second)
          (coordinate (triangulation.faces face).third) *
        Norm.Basic.normSq (faceCoefficient face)

constructive_injectivity ErrorControlledAffineTriangulatedRawEnergySample

namespace ErrorControlledAffineTriangulatedRawEnergySample

/-- Paying the explicit affine comparison budget derives the local face lower required by the exact triangulation layer.
-/
theorem
  face_energy_lower
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : ErrorControlledAffineTriangulatedRawEnergySample data
      coefficients sampleIndex cells)
    (face : Fin cellCount) :
    Cell.contribution
        ((cells face).toEnergyCell) <=
      AffineTriangle.triangleEnergy
        (fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex))
        (sample.triangulation.faces face) := by
  let triangle := sample.triangulation.faces face
  let coefficient := sample.faceCoefficient face
  let first := sample.coordinate triangle.first
  let second := sample.coordinate triangle.second
  let third := sample.coordinate triangle.third
  let primitiveFirst := sample.primitiveValue triangle.first
  let primitiveSecond := sample.primitiveValue triangle.second
  let primitiveThird := sample.primitiveValue triangle.third
  let error := sample.faceError face
  let contribution := Cell.contribution
    ((cells face).toEnergyCell)
  have shifted := Arithmetic.add_le_add_right_direct
    (sample.cell_energy_add_error_le_affine face) (-error.totalBudget)
  calc
    Cell.contribution
        ((cells face).toEnergyCell) =
        (contribution + error.totalBudget) + -error.totalBudget := by
      unfold contribution
      ring1
    _ <= coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient +
            -error.totalBudget := shifted
    _ = coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient -
            error.totalBudget := by ring1
    _ <= AffineTriangle.primitiveTriangleEnergy
          (Polygon.energyPrimitivePoint primitiveFirst)
          (Polygon.energyPrimitivePoint primitiveSecond)
          (Polygon.energyPrimitivePoint primitiveThird) :=
      error.affineEnergy_sub_totalBudget_le
    _ = AffineTriangle.triangleEnergy
          (fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex))
          (sample.triangulation.faces face) := rfl

/-- Forget error and affine sidecars only after deriving every local lower. -/
def
  toTriangulatedRawEnergySample
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : ErrorControlledAffineTriangulatedRawEnergySample data
      coefficients sampleIndex cells) :
    TriangulatedRawEnergySample data coefficients sampleIndex cells
      where
  vertexCount := sample.vertexCount
  triangulation := sample.triangulation
  primitive := fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex)
  boundary_matches := sample.boundary_matches
  face_energy_lower := sample.face_energy_lower

/-- Local quadrature budgets, exact incidence, and boundary matching prove the complete raw surface inequality. -/
theorem
  surfaceEnergy_le_raw
  {genus cellCount : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve} {coefficients : PreparedEnergySurface.GaussianVector genus}
    {sampleIndex : Nat}
    {cells : Fin cellCount -> PreparedEnergySurface.SurfaceCell curve coefficients}
    (sample : ErrorControlledAffineTriangulatedRawEnergySample data
      coefficients sampleIndex cells) :
    surfaceEnergy cells <=
      unnormalizedEnergyForm coefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  sample.toTriangulatedRawEnergySample.surfaceEnergy_le_raw

end ErrorControlledAffineTriangulatedRawEnergySample

set_option genInjectivity false in
/-- Genus-generic raw surface theorem assembled from locally error-controlled affine primitive triangles. -/
structure
  ErrorControlledAffineTriangulatedRawEnergyCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) where
  /-- For every coefficient vector, sample index and original cell, retain an error-controlled affine triangulation of
    that single cell. -/ sample : forall (coefficients : PreparedEnergySurface.GaussianVector genus) (sampleIndex : Nat)
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients),
    ErrorControlledAffineTriangulatedRawEnergySample data coefficients
      sampleIndex (fun _ : Fin 1 => cell)

constructive_injectivity ErrorControlledAffineTriangulatedRawEnergyCertificate

namespace ErrorControlledAffineTriangulatedRawEnergyCertificate

/-- Derive the raw surface lower bound from the retained local triangle bounds and exact finite incidence. -/
theorem
  toRawSurfaceLowerCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate :
      ErrorControlledAffineTriangulatedRawEnergyCertificate data) :
    RawSurfaceLowerCertificate data where
  lower := by
    intro coefficients sampleIndex cell
    exact (certificate.sample coefficients sampleIndex cell).surfaceEnergy_le_raw

/-- Package the derived surface lower theorem as the raw energy certificate. -/
def
  toRawCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate :
      ErrorControlledAffineTriangulatedRawEnergyCertificate data) :
    RawCertificate data :=
  certificate.toRawSurfaceLowerCertificate.toRawCertificate

end ErrorControlledAffineTriangulatedRawEnergyCertificate

set_option genInjectivity false in
/-- Genus-generic raw surface theorem whose local analytic input is given by affine coordinate triangles, not by
preassembled face-energy inequalities. -/
structure AffineTriangulatedRawEnergyCertificate {genus :
  Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) where
  /-- For every coefficient vector, sample index and original cell, retain its affine triangulation and exact local
    primitive comparisons. -/ sample : forall (coefficients : PreparedEnergySurface.GaussianVector genus) (sampleIndex :
    Nat)
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients),
    AffineTriangulatedRawEnergySample data coefficients sampleIndex
      (fun _ : Fin 1 => cell)

constructive_injectivity AffineTriangulatedRawEnergyCertificate

namespace AffineTriangulatedRawEnergyCertificate

/-- Derive the raw surface lower bound from the retained local triangle bounds and exact finite incidence. -/
theorem
  toRawSurfaceLowerCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : AffineTriangulatedRawEnergyCertificate data) :
    RawSurfaceLowerCertificate data where
  lower := by
    intro coefficients sampleIndex cell
    exact (certificate.sample coefficients sampleIndex cell).surfaceEnergy_le_raw

/-- Package the derived surface lower theorem as the raw energy certificate. -/
def
  toRawCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : AffineTriangulatedRawEnergyCertificate data) :
    RawCertificate data :=
  certificate.toRawSurfaceLowerCertificate.toRawCertificate

end AffineTriangulatedRawEnergyCertificate

set_option genInjectivity false in
/-- Genus-generic triangulated replacement for the global raw surface-lower field. The only analytic hypotheses are
local face inequalities. -/
structure TriangulatedRawEnergyCertificate {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) where
  /-- For every coefficient vector, sample index and original cell, retain a finite triangulation proving its local
    energy lower bound. -/ sample : forall (coefficients : PreparedEnergySurface.GaussianVector genus) (sampleIndex :
    Nat)
    (cell : PreparedEnergySurface.SurfaceCell curve coefficients),
    TriangulatedRawEnergySample data coefficients sampleIndex
      (fun _ : Fin 1 => cell)

constructive_injectivity TriangulatedRawEnergyCertificate

namespace TriangulatedRawEnergyCertificate

/-- Derive the raw surface lower bound from the retained local triangle bounds and exact finite incidence. -/
theorem
  toRawSurfaceLowerCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : TriangulatedRawEnergyCertificate data) :
    RawSurfaceLowerCertificate data where
  lower := by
    intro coefficients sampleIndex cell
    exact (certificate.sample coefficients sampleIndex cell).surfaceEnergy_le_raw

/-- Package the derived surface lower theorem as the raw energy certificate. -/
def toRawCertificate
  {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : TriangulatedRawEnergyCertificate data) :
    RawCertificate data :=
  certificate.toRawSurfaceLowerCertificate.toRawCertificate

end TriangulatedRawEnergyCertificate

end Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

end
