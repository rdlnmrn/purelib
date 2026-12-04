module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Auxiliary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Auxiliary.Uniform
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability

/-!
# Auxiliary quadrature refinement over the original implicit mesh

All original faces keep their spatial observations, fibers and derivative
banks. The mesh-level allowance sums the exact original face allowances
in full-turn units.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_sub sumFin_neg sumFin_congr sumFinBalanced sumFinBalanced_eq sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Refine the auxiliary grid on all original faces using the retained spatial curvature observations. -/
public def withQuarter (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) : CurvatureReading prepared spatialDepth extraDepth next := by
  let faces : DependentVector (fun index : Fin prepared.flat.faceCount =>
      Σ seed : FaceLift prepared index curvatureSeedWeights, seed.CurvatureObservation spatialDepth extraDepth next) :=
    reading.faces.map (fun _face found _exact => ⟨found.1, found.2.withQuarter next⟩)
  let total := sumFin (fun index : Fin prepared.flat.faceCount => (faces.get index).2.value)
  refine ⟨reading.mesh, reading.jets, faces, ?_, total, rfl⟩
  intro index
  dsimp only [faces]
  rw [DependentVector.map_get]
  exact ((reading.faces.get index).2.withQuarter_jet next).trans (reading.usesJet index)

/-- Each changed auxiliary entry retains its exact original face and spatial observation. -/
public theorem withQuarter_get (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) (index : Fin prepared.flat.faceCount) :
    let found := reading.faces.get index
    (reading.withQuarter next).faces.get index = ⟨found.1, found.2.withQuarter next⟩ :=
  DependentVector.map_get _ _ index

/-- Sum paid auxiliary bounds on the same indexed original mesh. -/
public theorem withQuarter_value_sub_le_of_faceBounds
    (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) {allowance : Fin prepared.flat.faceCount → Rational}
    (paid : ∀ index : Fin prepared.flat.faceCount,
      let found := (reading.faces.get index).2
      ratAbs (found.value - (found.withQuarter next).value) ≤ allowance index) :
    ratAbs (reading.value - (reading.withQuarter next).value) ≤ sumFin allowance := by
  let later := fun index : Fin prepared.flat.faceCount => ((reading.faces.get index).2.withQuarter next).value
  have updated : (reading.withQuarter next).value = sumFin later := by
    rw [(reading.withQuarter next).value_eq]
    apply sumFin_congr
    intro index
    rw [reading.withQuarter_get next index]
  rw [reading.value_eq, updated, ← sumFin_sub]
  apply Basic.max_le
  · exact sumFin_le (fun index => (Basic.le_max_left _ _).trans (paid index))
  · rw [← sumFin_neg]
    exact sumFin_le (fun index => (Basic.le_max_right _ _).trans (paid index))

/-- Compare the actual whole-mesh auxiliary refinement with the same original signed curvature reading. -/
public theorem withQuarter_value_sub_le (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) :
    ratAbs (reading.value - (reading.withQuarter next).value) ≤ sumFin (fun index : Fin prepared.flat.faceCount =>
      (reading.faces.get index).2.withQuarterAllowance next) :=
  reading.withQuarter_value_sub_le_of_faceBounds next
    (fun index => (reading.faces.get index).2.withQuarter_value_sub_le next)

/-- Sum the original face rates once, without depending on either grid resolution. -/
public def uniformQuarterRate (reading : CurvatureReading prepared spatialDepth extraDepth quarter) : Rational :=
  sumFinBalanced (fun index : Fin prepared.flat.faceCount =>
    let found := reading.faces.get index
    FaceLift.CurvatureObservation.uniformQuarterRate (found.1.prepareUniformSpatialVariation found.2.jet))

/-- The balanced auxiliary rate is the indexed sum of the original face estimates. -/
public theorem uniformQuarterRate_eq (reading : CurvatureReading prepared spatialDepth extraDepth quarter) :
    reading.uniformQuarterRate = sumFin (fun index : Fin prepared.flat.faceCount =>
      let found := reading.faces.get index
      FaceLift.CurvatureObservation.uniformQuarterRate (found.1.prepareUniformSpatialVariation found.2.jet)) :=
  sumFinBalanced_eq _

/-- The signed sum on the original mesh stays within the same uniform auxiliary factor. -/
public theorem value_abs_le_uniform (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (refined : 0 < extraDepth) : ratAbs reading.value ≤ reading.uniformQuarterRate := by
  rw [reading.value_eq, reading.uniformQuarterRate_eq]
  exact (abs_sumFin_le _).trans (sumFin_le fun index =>
    let found := reading.faces.get index
    found.2.value_abs_le_uniform refined (found.1.prepareUniformSpatialVariation found.2.jet))

/-- The actual auxiliary-grid change has a geometric bound independent of the spatial resolution. -/
public theorem withQuarter_value_sub_le_uniform (reading : CurvatureReading prepared spatialDepth extraDepth quarter)
    (next : QuarterPeriod.Quadrature) (refined : 0 < extraDepth) :
    ratAbs (reading.value - (reading.withQuarter next).value) ≤
      reading.uniformQuarterRate * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth) := by
  let width := (1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth
  let rates := fun index : Fin prepared.flat.faceCount =>
    let found := reading.faces.get index
    FaceLift.CurvatureObservation.uniformQuarterRate (found.1.prepareUniformSpatialVariation found.2.jet)
  have comparison := reading.withQuarter_value_sub_le_of_faceBounds next
    (allowance := fun index => rates index * width) (fun index => by
      let found := reading.faces.get index
      exact found.2.withQuarter_value_sub_le_uniform next refined (found.1.prepareUniformSpatialVariation found.2.jet))
  exact comparison.trans_eq ((sumFin_mul_right rates width).trans
    (congrArg (fun value => value * width) reading.uniformQuarterRate_eq.symm))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
