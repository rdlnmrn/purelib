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
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Integration.Energy.AffineTriangle.Box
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
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

public import Purelib.Curves.Hyperelliptic.Integration.Surface.Energy.GenusOneFace
public import Purelib.Curves.Hyperelliptic.Integration.Surface.Energy.Triangulated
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
# Genus-one unit triangulated surface energy certificates
-/

open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Riemann.Periods.PeriodMatrix (PeriodData sampledMatrix sampledMatrix_apply)

set_option genInjectivity false in
/-- One genus-one unit-differential triangulation with its positive lower energy distributed across an arbitrary finite
bank of faces. Unlike the selected-face interface below, this records the genuinely local situation in which several
triangles jointly carry the reference-box energy. -/
structure
  GenusOneUnitDistributedTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) where
  /-- The retained finite number of triangulation vertices. -/ vertexCount : Nat
  /-- The retained finite number of oriented triangle faces. -/ faceCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/ triangulation :
    Triangulation vertexCount faceCount
  /-- The retained primitive pair at each original triangulation vertex. -/ primitive : Fin vertexCount ->
    PrimitivePoint
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
    boundary_matches :
    edgeListArea primitive
        triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.bMatrix sampleIndex))
  /-- The retained rational energy lower bound assigned to each original oriented face. -/ faceLower : Fin faceCount ->
    Fraction.Rational
  /-- The finite sum of retained face lower bounds dominates the full unit reference energy. -/
    unit_energy_le_faceLowerSum :
    genusOneRawEnergy curve <=
      FiniteSum.Fin.sumFin faceLower
  /-- Each retained face lower bound is bounded by the energy of that same oriented primitive triangle. -/
    face_energy_lower : forall face : Fin faceCount,
    faceLower face <= AffineTriangle.triangleEnergy primitive (triangulation.faces face)

constructive_injectivity GenusOneUnitDistributedTriangulatedSurfaceSample

namespace GenusOneUnitDistributedTriangulatedSurfaceSample

/-- Exact cancellation of internal oriented edges identifies the sum of all face energies with the displayed
unit-differential period pairing. -/
theorem
  triangleEnergySum_eq_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitDistributedTriangulatedSurfaceSample data sampleIndex)
        :
    FiniteSum.Fin.sumFin (fun face =>
        AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face)) =
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) := by
  let coefficients := genusOneUnitCoefficients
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

/-- The retained local face bounds and exact incidence bound the unit reference energy by the sampled raw period
pairing. -/
theorem
  unitEnergy_le_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitDistributedTriangulatedSurfaceSample data sampleIndex)
        :
    genusOneRawEnergy curve <=
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  sample.unit_energy_le_faceLowerSum.trans
    ((Order.Positivity.sumFin_mono sample.faceLower
      (fun face =>
        AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face))
      sample.face_energy_lower).trans_eq sample.triangleEnergySum_eq_raw)

end GenusOneUnitDistributedTriangulatedSurfaceSample

namespace GenusOneCanonicalFaceLowerCertificate

/-- The explicit commutator boundary is the unit coefficient combination of the two sampled genus-one period entries. -/
theorem
  commutatorBoundary_matches
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    edgeListArea
        (Triangulation.genusOneCommutatorPrimitive
          (Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0))
          (Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)))
        Triangulation.genusOneCommutatorTriangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.bMatrix sampleIndex)) := by
  rw [Triangulation.genusOneCommutatorTriangulation_boundaryArea]
  unfold Polygon.energyBoundaryArea
  rw [FiniteSum.Fin.sumFin_succ,
    periodCombination_genusOne_unit,
    periodCombination_genusOne_unit]
  change _ = _ + 0
  rw [Basic.add_zero]

/-- Two identical half-energy lower entries sum to the full reference energy. -/
theorem
  unitEnergy_le_halfFaceLowerSum
    {curve : Basic.HyperellipticCurve 1} :
    genusOneRawEnergy curve =
      FiniteSum.Fin.sumFin (fun _ : Fin 2 =>
        genusOneRawEnergy curve / 2) := by
  rw [FiniteSum.Fin.sumFin_succ,
    FiniteSum.Fin.sumFin_succ]
  change genusOneRawEnergy curve =
    genusOneRawEnergy curve / 2 +
      (genusOneRawEnergy curve / 2 + 0)
  rw [_root_.add_zero]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    genusOneRawEnergy curve =
        genusOneRawEnergy curve *
          ((2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹) := by
      rw [show (2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹ = 1 by decide]
      ring1
    _ = genusOneRawEnergy curve * 2⁻¹ +
        genusOneRawEnergy curve * 2⁻¹ := by
      ring1

/-- The one independent canonical face bound supplies both oriented faces of the explicit commutator triangulation. -/
theorem
  halfFaceLower_le_triangleEnergy
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data)
    (sampleIndex : Nat) (face : Fin 2) :
    genusOneRawEnergy curve / 2 <=
      AffineTriangle.triangleEnergy
        (Triangulation.genusOneCommutatorPrimitive
          (Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0))
          (Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)))
        (Triangulation.genusOneCommutatorTriangulation.faces face) := by
  rcases face with ⟨value, bound⟩
  cases value with
  | zero =>
      change genusOneRawEnergy curve / 2 <=
        AffineTriangle.triangleEnergy
          (Triangulation.genusOneCommutatorPrimitive
            (Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0))
            (Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)))
          (Triangulation.genusOneCommutatorTriangulation.faces (0 : Fin 2))
      rw [Triangulation.genusOneCommutatorFirstFaceEnergy]
      exact certificate.lower sampleIndex
  | succ value =>
      cases value with
      | zero =>
          change genusOneRawEnergy curve / 2 <=
            AffineTriangle.triangleEnergy
              (Triangulation.genusOneCommutatorPrimitive
                (Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0))
                (Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)))
              (Triangulation.genusOneCommutatorTriangulation.faces (1 : Fin 2))
          rw [Triangulation.genusOneCommutatorSecondFaceEnergy]
          have secondLower :
              genusOneRawEnergy curve / 2 <=
                genusOneUnitSecondTriangleEnergy data sampleIndex := by
            rw [← genusOneUnitFirstTriangleEnergy_eq_second data
              sampleIndex]
            exact certificate.lower sampleIndex
          exact secondLower
      | succ value =>
          exact False.elim
            (Nat.not_lt_zero value
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- Realize the canonical half-face certificate on the explicit two-triangle commutator mesh. Each face receives exactly
half of the checked reference energy, so the distributed lower sum is the full unit energy. -/
def
  toDistributedTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data)
    (sampleIndex : Nat) :
    GenusOneUnitDistributedTriangulatedSurfaceSample data sampleIndex
      where
    vertexCount := 4
    faceCount := 2
    triangulation := Triangulation.genusOneCommutatorTriangulation
    primitive := Triangulation.genusOneCommutatorPrimitive
      (Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0))
      (Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0))
    boundary_matches :=
      commutatorBoundary_matches
      data sampleIndex
    faceLower := fun _ =>
      genusOneRawEnergy curve / 2
    unit_energy_le_faceLowerSum :=
      le_of_eq unitEnergy_le_halfFaceLowerSum
    face_energy_lower :=
      certificate.halfFaceLower_le_triangleEnergy sampleIndex

/-- The canonical two-face mesh derives the same unit surface theorem through actual finite incidence, rather than
bypassing the triangulation algebra. -/
theorem
  unitEnergy_le_raw_via_commutatorTriangulation
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data)
    (sampleIndex : Nat) :
    genusOneRawEnergy curve <=
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  GenusOneUnitDistributedTriangulatedSurfaceSample.unitEnergy_le_raw
    (certificate.toDistributedTriangulatedSurfaceSample sampleIndex)

end GenusOneCanonicalFaceLowerCertificate

set_option genInjectivity false in
/-- One genus-one unit-differential triangulation. Its number of triangles is independent of the single reference box:
one selected face dominates that box's positive lower energy, while every other oriented face is nonnegative. -/
structure GenusOneUnitTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) where
  /-- The retained finite number of triangulation vertices. -/ vertexCount : Nat
  /-- The retained finite number of oriented triangle faces. -/ faceCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/ triangulation :
    Triangulation vertexCount faceCount
  /-- The retained primitive pair at each original triangulation vertex. -/ primitive : Fin vertexCount ->
    PrimitivePoint
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
    boundary_matches :
    edgeListArea primitive
        triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.bMatrix sampleIndex))
  /-- Every original oriented primitive triangle has nonnegative energy. -/ face_energy_nonnegative : forall face : Fin
    faceCount,
    0 <= AffineTriangle.triangleEnergy primitive (triangulation.faces face)
  /-- The retained original face that carries the unit reference energy lower bound. -/ positiveFace : Fin faceCount
  /-- The selected original primitive triangle dominates the unit reference energy. -/ unit_energy_le_face :
    genusOneRawEnergy curve <=
    AffineTriangle.triangleEnergy primitive (triangulation.faces positiveFace)

constructive_injectivity GenusOneUnitTriangulatedSurfaceSample

namespace GenusOneUnitTriangulatedSurfaceSample

/-- View the selected-face presentation as a distributed lower certificate: the selected face receives the full
reference lower and every other face receives zero. -/
def
  toDistributedTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitTriangulatedSurfaceSample data sampleIndex) :
    GenusOneUnitDistributedTriangulatedSurfaceSample data sampleIndex
      where
  vertexCount := sample.vertexCount
  faceCount := sample.faceCount
  triangulation := sample.triangulation
  primitive := sample.primitive
  boundary_matches := sample.boundary_matches
  faceLower := fun face =>
    if face = sample.positiveFace then
      genusOneRawEnergy curve
    else 0
  unit_energy_le_faceLowerSum := by
    rw [FiniteSum.Fin.sumFin_ite_eq]
  face_energy_lower := by
    intro face
    by_cases equal : face = sample.positiveFace
    · rw [ite_eq_left equal, equal]
      exact sample.unit_energy_le_face
    · rw [ite_eq_right equal]
      exact sample.face_energy_nonnegative face

/-- Exact incidence cancellation identifies the whole oriented triangle bank with the unit-differential raw period
energy. -/
theorem
  triangleEnergySum_eq_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitTriangulatedSurfaceSample data sampleIndex) :
    FiniteSum.Fin.sumFin (fun face =>
        AffineTriangle.triangleEnergy sample.primitive (sample.triangulation.faces face)) =
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=

    GenusOneUnitDistributedTriangulatedSurfaceSample.triangleEnergySum_eq_raw
    sample.toDistributedTriangulatedSurfaceSample

/-- The retained local face bounds and exact incidence bound the unit reference energy by the sampled raw period
pairing. -/
theorem
  unitEnergy_le_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitTriangulatedSurfaceSample data sampleIndex) :
    genusOneRawEnergy curve <=
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  GenusOneUnitDistributedTriangulatedSurfaceSample.unitEnergy_le_raw
    sample.toDistributedTriangulatedSurfaceSample

end GenusOneUnitTriangulatedSurfaceSample

set_option genInjectivity false in
/-- Boundary-matching, affine primitive-vertex, face-area, and positive-face laws for an affine triangulated
genus-one unit surface sample. -/
structure GenusOneUnitAffineTriangulatedSurfaceLaws
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat)
    (vertexCount faceCount : Nat)
    (triangulation : Triangulation vertexCount faceCount)
    (coordinate : Fin vertexCount -> Basic.Canonical)
    (primitive : Fin vertexCount -> PrimitivePoint)
    (faceCoefficient : Fin faceCount -> Basic.Canonical)
    (positiveFace : Fin faceCount) : Prop where
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
  boundary_matches :
    edgeListArea primitive triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination genusOneUnitCoefficients (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination genusOneUnitCoefficients (sampledMatrix data.bMatrix sampleIndex))
  /-- The first primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_first : forall face : Fin faceCount,
    primitive (triangulation.faces face).first =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).first)
  /-- The second primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_second : forall face : Fin faceCount,
    primitive (triangulation.faces face).second =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).second)
  /-- The third primitive vertex equals this face coefficient applied to its original coordinate. -/
  primitive_third : forall face : Fin faceCount,
    primitive (triangulation.faces face).third =
      AffineTriangle.affineEnergyPrimitive (faceCoefficient face)
        (coordinate (triangulation.faces face).third)
  /-- Every original coordinate triangle has nonnegative oriented area. -/
  face_area_nonnegative : forall face : Fin faceCount,
    0 <= coordinateTriangleArea
      (coordinate (triangulation.faces face).first)
      (coordinate (triangulation.faces face).second)
      (coordinate (triangulation.faces face).third)
  /-- The selected face coordinate area times its coefficient squared norm dominates the unit reference energy. -/
  unit_energy_le_affine_face :
    genusOneRawEnergy curve <=
      coordinateTriangleArea
          (coordinate (triangulation.faces positiveFace).first)
          (coordinate (triangulation.faces positiveFace).second)
          (coordinate (triangulation.faces positiveFace).third) *
        Norm.Basic.normSq (faceCoefficient positiveFace)

set_option genInjectivity false in
/-- Affine local presentation of one genus-one unit surface. Every face is an explicitly oriented rational coordinate
triangle carrying one rational constant differential model. Nonnegativity and the selected positive-face lower bound are
transported to primitive energy by the exact affine Jacobian theorem. -/
structure GenusOneUnitAffineTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) where
  /-- The retained finite number of triangulation vertices. -/
  vertexCount : Nat
  /-- The retained finite number of oriented triangle faces. -/
  faceCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/
  triangulation : Triangulation vertexCount faceCount
  /-- The retained Gaussian rational coordinate of each original triangulation vertex. -/
  coordinate : Fin vertexCount -> Basic.Canonical
  /-- The retained primitive pair at each original triangulation vertex. -/
  primitive : Fin vertexCount -> PrimitivePoint
  /-- The retained constant Gaussian differential coefficient for each original face. -/
  faceCoefficient : Fin faceCount -> Basic.Canonical
  /-- The retained original face that carries the unit reference energy lower bound. -/
  positiveFace : Fin faceCount
  /-- Boundary-matching, affine primitive, area, and positive-face laws for this sample. -/
  laws : GenusOneUnitAffineTriangulatedSurfaceLaws data sampleIndex vertexCount faceCount
    triangulation coordinate primitive faceCoefficient positiveFace

constructive_injectivity GenusOneUnitAffineTriangulatedSurfaceSample

namespace GenusOneUnitAffineTriangulatedSurfaceSample

/-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
theorem boundary_matches
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex) :
    edgeListArea sample.primitive sample.triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination genusOneUnitCoefficients (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination genusOneUnitCoefficients (sampledMatrix data.bMatrix sampleIndex)) :=
  sample.laws.boundary_matches

/-- The first primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_first
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    sample.primitive (sample.triangulation.faces face).first =
      AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
        (sample.coordinate (sample.triangulation.faces face).first) :=
  sample.laws.primitive_first face

/-- The second primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_second
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    sample.primitive (sample.triangulation.faces face).second =
      AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
        (sample.coordinate (sample.triangulation.faces face).second) :=
  sample.laws.primitive_second face

/-- The third primitive vertex equals this face coefficient applied to its original coordinate. -/
theorem primitive_third
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    sample.primitive (sample.triangulation.faces face).third =
      AffineTriangle.affineEnergyPrimitive (sample.faceCoefficient face)
        (sample.coordinate (sample.triangulation.faces face).third) :=
  sample.laws.primitive_third face

/-- Every original coordinate triangle has nonnegative oriented area. -/
theorem face_area_nonnegative
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    0 <= coordinateTriangleArea
      (sample.coordinate (sample.triangulation.faces face).first)
      (sample.coordinate (sample.triangulation.faces face).second)
      (sample.coordinate (sample.triangulation.faces face).third) :=
  sample.laws.face_area_nonnegative face

/-- The selected face coordinate area times its coefficient squared norm dominates the unit reference energy. -/
theorem unit_energy_le_affine_face
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex) :
    genusOneRawEnergy curve <=
      coordinateTriangleArea
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).first)
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).second)
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).third) *
        Norm.Basic.normSq (sample.faceCoefficient sample.positiveFace) :=
  sample.laws.unit_energy_le_affine_face

/-- Every original oriented primitive triangle has nonnegative energy. -/
theorem
  face_energy_nonnegative
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data
      sampleIndex)
    (face : Fin sample.faceCount) :
    0 <= AffineTriangle.triangleEnergy sample.primitive
      (sample.triangulation.faces face) := by
  let triangle := sample.triangulation.faces face
  let first := sample.coordinate triangle.first
  let second := sample.coordinate triangle.second
  let third := sample.coordinate triangle.third
  let coefficient := sample.faceCoefficient face
  calc
    0 <= coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient :=
      Arithmetic.mul_nonneg_direct
        (sample.face_area_nonnegative face)
        (Norm.Basic.normSq_nonneg coefficient)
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

/-- The selected original primitive triangle dominates the unit reference energy. -/
theorem
  unit_energy_le_face
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data
      sampleIndex) :
    genusOneRawEnergy curve <=
      AffineTriangle.triangleEnergy sample.primitive
        (sample.triangulation.faces sample.positiveFace) := by
  let triangle := sample.triangulation.faces sample.positiveFace
  let first := sample.coordinate triangle.first
  let second := sample.coordinate triangle.second
  let third := sample.coordinate triangle.third
  let coefficient := sample.faceCoefficient sample.positiveFace
  calc
    genusOneRawEnergy curve <=
        coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient :=
      sample.unit_energy_le_affine_face
    _ = AffineTriangle.primitiveTriangleEnergy
          (AffineTriangle.affineEnergyPrimitive coefficient first)
          (AffineTriangle.affineEnergyPrimitive coefficient second)
          (AffineTriangle.affineEnergyPrimitive coefficient third) :=
      (AffineTriangle.affinePrimitiveTriangleEnergy_eq coefficient first second third).symm
    _ = AffineTriangle.triangleEnergy sample.primitive
          (sample.triangulation.faces sample.positiveFace) := by
      unfold AffineTriangle.triangleEnergy AffineTriangle.primitiveTriangleEnergy
      rw [sample.primitive_first sample.positiveFace,
        sample.primitive_second sample.positiveFace,
        sample.primitive_third sample.positiveFace]

/-- Retain the original triangulation and primitive vertices after deriving their face bounds from the affine model. -/
def
  toUnitTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data
      sampleIndex) :
    GenusOneUnitTriangulatedSurfaceSample data sampleIndex where
  vertexCount := sample.vertexCount
  faceCount := sample.faceCount
  triangulation := sample.triangulation
  primitive := sample.primitive
  boundary_matches := sample.boundary_matches
  face_energy_nonnegative := sample.face_energy_nonnegative
  positiveFace := sample.positiveFace
  unit_energy_le_face := sample.unit_energy_le_face

/-- The retained local face bounds and exact incidence bound the unit reference energy by the sampled raw period
pairing. -/
theorem
  unitEnergy_le_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitAffineTriangulatedSurfaceSample data
      sampleIndex) :
    genusOneRawEnergy curve <=
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  sample.toUnitTriangulatedSurfaceSample.unitEnergy_le_raw

end GenusOneUnitAffineTriangulatedSurfaceSample

set_option genInjectivity false in
/-- Per-face affine differential coefficients, error comparison certificates, and selected positive face for a
genus-one unit triangulated surface sample. -/
structure GenusOneUnitErrorControlledFaceModel
    (vertexCount faceCount : Nat)
    (triangulation : Triangulation vertexCount faceCount)
    (coordinate primitiveValue : Fin vertexCount -> Basic.Canonical) where
  /-- The retained constant Gaussian differential coefficient for each original face. -/
  faceCoefficient : Fin faceCount -> Basic.Canonical
  /-- The retained comparison certificate for the three original primitive vertices and their local affine model. -/
  faceError : forall face : Fin faceCount,
    AffineTriangle.AffineTriangleErrorCertificate (faceCoefficient face)
      (coordinate (triangulation.faces face).first)
      (coordinate (triangulation.faces face).second)
      (coordinate (triangulation.faces face).third)
      (primitiveValue (triangulation.faces face).first)
      (primitiveValue (triangulation.faces face).second)
      (primitiveValue (triangulation.faces face).third)
  /-- The retained original face that carries the unit reference energy lower bound. -/
  positiveFace : Fin faceCount

set_option genInjectivity false in
/-- Boundary-matching, face-budget, and positive-face laws for an error-controlled affine triangulated genus-one unit
surface sample. -/
structure GenusOneUnitErrorControlledAffineTriangulatedSurfaceLaws
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat)
    (vertexCount faceCount : Nat)
    (triangulation : Triangulation vertexCount faceCount)
    (coordinate primitiveValue : Fin vertexCount -> Basic.Canonical)
    (faceModel : GenusOneUnitErrorControlledFaceModel vertexCount faceCount
      triangulation coordinate primitiveValue) : Prop where
  /-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
  boundary_matches :
    edgeListArea
        (fun vertex => Polygon.energyPrimitivePoint (primitiveValue vertex))
        triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.bMatrix sampleIndex))
  /-- Each original face affine energy pays its full retained primitive comparison budget. -/
  face_error_le_affine :
    forall face : Fin faceCount,
    (faceModel.faceError face).totalBudget <=
      coordinateTriangleArea
          (coordinate (triangulation.faces face).first)
          (coordinate (triangulation.faces face).second)
          (coordinate (triangulation.faces face).third) *
        Norm.Basic.normSq (faceModel.faceCoefficient face)
  /-- The selected affine face pays both the unit reference energy and its retained primitive comparison budget. -/
  unit_energy_add_error_le_affine :
    genusOneRawEnergy curve +
        (faceModel.faceError faceModel.positiveFace).totalBudget <=
      coordinateTriangleArea
          (coordinate (triangulation.faces faceModel.positiveFace).first)
          (coordinate (triangulation.faces faceModel.positiveFace).second)
          (coordinate (triangulation.faces faceModel.positiveFace).third) *
        Norm.Basic.normSq
          (faceModel.faceCoefficient faceModel.positiveFace)

set_option genInjectivity false in
/-- Error-controlled affine presentation of one genus-one unit surface. Primitive vertices may differ from their local
affine models; each face pays the resulting three-term square budget. -/
structure GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) where
  /-- The retained finite number of triangulation vertices. -/
  vertexCount : Nat
  /-- The retained finite number of oriented triangle faces. -/
  faceCount : Nat
  /-- The original finite oriented triangle incidence with its exact boundary cancellation. -/
  triangulation : Triangulation vertexCount faceCount
  /-- The retained Gaussian rational coordinate of each original triangulation vertex. -/
  coordinate : Fin vertexCount -> Basic.Canonical
  /-- The retained Gaussian primitive value at each original triangulation vertex. -/
  primitiveValue : Fin vertexCount -> Basic.Canonical
  /-- The retained face differential coefficients, comparison certificates, and selected positive face. -/
  faceModel : GenusOneUnitErrorControlledFaceModel vertexCount faceCount
    triangulation coordinate primitiveValue
  /-- Boundary-matching, face-budget, and positive-face laws for this sample. -/
  laws : GenusOneUnitErrorControlledAffineTriangulatedSurfaceLaws data sampleIndex
    vertexCount faceCount triangulation coordinate primitiveValue faceModel

constructive_injectivity GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample

namespace GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample

/-- The retained constant Gaussian differential coefficient for each original face. -/
abbrev faceCoefficient
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex) :
    Fin sample.faceCount -> Basic.Canonical :=
  sample.faceModel.faceCoefficient

/-- The retained comparison certificate for the three original primitive vertices and their local affine model. -/
abbrev faceError
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    AffineTriangle.AffineTriangleErrorCertificate (sample.faceCoefficient face)
      (sample.coordinate (sample.triangulation.faces face).first)
      (sample.coordinate (sample.triangulation.faces face).second)
      (sample.coordinate (sample.triangulation.faces face).third)
      (sample.primitiveValue (sample.triangulation.faces face).first)
      (sample.primitiveValue (sample.triangulation.faces face).second)
      (sample.primitiveValue (sample.triangulation.faces face).third) :=
  sample.faceModel.faceError face

/-- The retained original face that carries the unit reference energy lower bound. -/
abbrev positiveFace
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex) :
    Fin sample.faceCount :=
  sample.faceModel.positiveFace

/-- The original oriented boundary area is exactly the period-combination boundary area at this sample. -/
theorem boundary_matches
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex) :
    edgeListArea
        (fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex))
        sample.triangulation.boundary =
      Polygon.energyBoundaryArea
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex))
        (periodCombination
          genusOneUnitCoefficients
          (sampledMatrix data.bMatrix sampleIndex)) :=
  sample.laws.boundary_matches

/-- Each original face affine energy pays its full retained primitive comparison budget. -/
theorem face_error_le_affine
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex)
    (face : Fin sample.faceCount) :
    (sample.faceError face).totalBudget <=
      coordinateTriangleArea
          (sample.coordinate (sample.triangulation.faces face).first)
          (sample.coordinate (sample.triangulation.faces face).second)
          (sample.coordinate (sample.triangulation.faces face).third) *
        Norm.Basic.normSq (sample.faceCoefficient face) :=
  sample.laws.face_error_le_affine face

/-- The selected affine face pays both the unit reference energy and its retained primitive comparison budget. -/
theorem unit_energy_add_error_le_affine
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample : GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data sampleIndex) :
    genusOneRawEnergy curve +
        (sample.faceError sample.positiveFace).totalBudget <=
      coordinateTriangleArea
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).first)
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).second)
          (sample.coordinate (sample.triangulation.faces sample.positiveFace).third) *
        Norm.Basic.normSq
          (sample.faceCoefficient sample.positiveFace) :=
  sample.laws.unit_energy_add_error_le_affine

/-- Every original oriented primitive triangle has nonnegative energy. -/
theorem
  face_energy_nonnegative
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data
        sampleIndex)
    (face : Fin sample.faceCount) :
    0 <= AffineTriangle.triangleEnergy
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
  calc
    0 <= coordinateTriangleArea first second third *
          Norm.Basic.normSq coefficient -
            error.totalBudget :=
      Arithmetic.sub_nonneg_direct
        (sample.face_error_le_affine face)
    _ <= AffineTriangle.primitiveTriangleEnergy
          (Polygon.energyPrimitivePoint primitiveFirst)
          (Polygon.energyPrimitivePoint primitiveSecond)
          (Polygon.energyPrimitivePoint primitiveThird) :=
      error.affineEnergy_sub_totalBudget_le
    _ = AffineTriangle.triangleEnergy
          (fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex))
          (sample.triangulation.faces face) := rfl

/-- The selected original primitive triangle dominates the unit reference energy. -/
theorem
  unit_energy_le_face
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data
        sampleIndex) :
    genusOneRawEnergy curve <=
      AffineTriangle.triangleEnergy
        (fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex))
        (sample.triangulation.faces sample.positiveFace) := by
  let triangle := sample.triangulation.faces sample.positiveFace
  let coefficient := sample.faceCoefficient sample.positiveFace
  let first := sample.coordinate triangle.first
  let second := sample.coordinate triangle.second
  let third := sample.coordinate triangle.third
  let primitiveFirst := sample.primitiveValue triangle.first
  let primitiveSecond := sample.primitiveValue triangle.second
  let primitiveThird := sample.primitiveValue triangle.third
  let error := sample.faceError sample.positiveFace
  have shifted := Arithmetic.add_le_add_right_direct
    sample.unit_energy_add_error_le_affine (-error.totalBudget)
  calc
    genusOneRawEnergy curve =
        (genusOneRawEnergy curve +
          error.totalBudget) + -error.totalBudget := by ring1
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
          (sample.triangulation.faces sample.positiveFace) := rfl

/-- Retain the original triangulation and primitive vertices after deriving their face bounds from the affine model. -/
def
  toUnitTriangulatedSurfaceSample
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data
        sampleIndex) :
    GenusOneUnitTriangulatedSurfaceSample data sampleIndex where
  vertexCount := sample.vertexCount
  faceCount := sample.faceCount
  triangulation := sample.triangulation
  primitive := fun vertex => Polygon.energyPrimitivePoint (sample.primitiveValue vertex)
  boundary_matches := sample.boundary_matches
  face_energy_nonnegative := sample.face_energy_nonnegative
  positiveFace := sample.positiveFace
  unit_energy_le_face := sample.unit_energy_le_face

/-- The retained local face bounds and exact incidence bound the unit reference energy by the sampled raw period
pairing. -/
theorem
  unitEnergy_le_raw
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve} {sampleIndex : Nat}
    (sample :
      GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data
        sampleIndex) :
    genusOneRawEnergy curve <=
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) :=
  sample.toUnitTriangulatedSurfaceSample.unitEnergy_le_raw

end GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample

set_option genInjectivity false in
/-- A distributed triangulated unit surface at every synchronized genus-one sample. This is the certificate-level form
of the exact two-dimensional surface assembly. -/
structure
  GenusOneUnitDistributedTriangulatedSurfaceCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- At every synchronized sample, retain the original triangulated unit surface with distributed face lower bounds. -/
    sample : forall sampleIndex : Nat,
    GenusOneUnitDistributedTriangulatedSurfaceSample data sampleIndex

constructive_injectivity GenusOneUnitDistributedTriangulatedSurfaceCertificate

namespace GenusOneUnitDistributedTriangulatedSurfaceCertificate

/-- Package the derived unit surface inequality at every synchronized sample. -/
theorem
  toUnitSurfaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      GenusOneUnitDistributedTriangulatedSurfaceCertificate data) :
    GenusOneUnitSurfaceLowerCertificate data where
  lower := by
    intro sampleIndex
    exact (certificate.sample sampleIndex).unitEnergy_le_raw

end GenusOneUnitDistributedTriangulatedSurfaceCertificate

namespace GenusOneCanonicalFaceLowerCertificate

/-- Package the canonical two-face commutator construction at every sample. -/
def
  toDistributedTriangulatedSurfaceCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data) :
    GenusOneUnitDistributedTriangulatedSurfaceCertificate data where
  sample := certificate.toDistributedTriangulatedSurfaceSample

/-- Certificate-level route from the independent half-face bound through the explicit finite commutator triangulation to
the unit surface lower theorem. -/
theorem
  toUnitSurfaceLowerCertificate_via_commutatorTriangulation
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data) :
    GenusOneUnitSurfaceLowerCertificate data :=

    GenusOneUnitDistributedTriangulatedSurfaceCertificate.toUnitSurfaceLowerCertificate
    certificate.toDistributedTriangulatedSurfaceCertificate

end GenusOneCanonicalFaceLowerCertificate

set_option genInjectivity false in
/-- The reduced genus-one surface input with a genuine triangulated witness at every synchronized sample of the standard
unit differential. -/
structure GenusOneUnitTriangulatedSurfaceCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- At every synchronized sample, retain a triangulated unit surface with one selected positive face. -/ sample :
    forall sampleIndex : Nat,
    GenusOneUnitTriangulatedSurfaceSample data sampleIndex

constructive_injectivity GenusOneUnitTriangulatedSurfaceCertificate

namespace GenusOneUnitTriangulatedSurfaceCertificate

/-- Package the derived unit surface inequality at every synchronized sample. -/
theorem
  toUnitSurfaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneUnitTriangulatedSurfaceCertificate data) :
    GenusOneUnitSurfaceLowerCertificate data where
  lower := by
    intro sampleIndex
    exact (certificate.sample sampleIndex).unitEnergy_le_raw

end GenusOneUnitTriangulatedSurfaceCertificate

set_option genInjectivity false in
/-- The reduced genus-one surface input with affine local differential models on every oriented triangle at every
synchronized sample. -/
structure
  GenusOneUnitAffineTriangulatedSurfaceCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- At every synchronized sample, retain the affine coordinate models and selected positive face on the original
    triangulation. -/ sample : forall sampleIndex : Nat,
    GenusOneUnitAffineTriangulatedSurfaceSample data sampleIndex

constructive_injectivity GenusOneUnitAffineTriangulatedSurfaceCertificate

namespace GenusOneUnitAffineTriangulatedSurfaceCertificate

/-- Package the derived unit surface inequality at every synchronized sample. -/
theorem
  toUnitSurfaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneUnitAffineTriangulatedSurfaceCertificate
      data) :
    GenusOneUnitSurfaceLowerCertificate data where
  lower := by
    intro sampleIndex
    exact (certificate.sample sampleIndex).unitEnergy_le_raw

end GenusOneUnitAffineTriangulatedSurfaceCertificate

set_option genInjectivity false in
/-- Genus-one unit surface whose finite primitive vertices are compared with local affine models through explicit
rational error budgets. -/
structure
  GenusOneUnitErrorControlledAffineTriangulatedSurfaceCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- At every synchronized sample, retain the original affine face models and their paid primitive comparison budgets.
  -/
  sample : forall sampleIndex : Nat,
    GenusOneUnitErrorControlledAffineTriangulatedSurfaceSample data
      sampleIndex

constructive_injectivity GenusOneUnitErrorControlledAffineTriangulatedSurfaceCertificate

namespace GenusOneUnitErrorControlledAffineTriangulatedSurfaceCertificate

/-- Package the derived unit surface inequality at every synchronized sample. -/
theorem
  toUnitSurfaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      GenusOneUnitErrorControlledAffineTriangulatedSurfaceCertificate
        data) :
    GenusOneUnitSurfaceLowerCertificate data where
  lower := by
    intro sampleIndex
    exact (certificate.sample sampleIndex).unitEnergy_le_raw

end GenusOneUnitErrorControlledAffineTriangulatedSurfaceCertificate

end Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

end
