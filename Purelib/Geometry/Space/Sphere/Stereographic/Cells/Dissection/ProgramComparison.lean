module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Integration.Polynomial.Gaussian.Segment.Rational

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original dissection moments and saved program samples

The two original constructions retain their own map and derivative banks. Their
first-partial equations identify the coefficient tables, and Green's theorem
reads the samples of the saved programs at the same finite stage.
-/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.ProgramComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vector_ext)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)

/-- The independently retained original triangle maps have the same quadrant owner. -/
public theorem triangle_maps (index : Quadrant) :
    Integral.triangleMaps.get index = Original.triangleMaps.get index :=
  (Integral.triangleMaps_get index).trans (Original.triangleOriginal index).symm

/-- The retained triangle coefficient tables agree at every quadrant and finite stage.

The comparison uses each actual derivative bank's original equations; it does
not reconstruct either bank or identify their other cached fields.
-/
public theorem triangle_coefficients (index : Quadrant) (stage : Nat) :
    Triangle.Integral.coefficients (Integral.triangleExpressions.get index) stage =
      (Original.triangleCoefficients stage).get index := by
  rw [Original.triangleCoefficients_get]
  apply vector_ext
  intro direction
  rw [Triangle.Integral.coefficients, PolynomialForm.Pullback.coefficients_get,
    PolynomialForm.Pullback.coefficients_get]
  have same := triangle_maps index
  have first (component : Fin 2) :
      (((Integral.triangleExpressions.get index).first.get direction).get component) =
        (((Original.triangleExpressions.get index).first.get direction).get component) :=
    ((Integral.triangleExpressions.get index).first_eq direction component).trans
      ((congrArg (fun map : RationalMap =>
        (Point.environment map component).derivative direction)
        same).trans ((Original.triangleExpressions.get index).first_eq direction component).symm)
  rw [first 0, first 1, same]

/-- The actual family and dissection triangle restrictions agree on all four sides. -/
public theorem triangle_family (index : Quadrant) (stage : Nat) :
    let family := Integral.triangleFamilies.get index stage
    let boundary := (Original.triangleBoundary (Original.triangleCoefficients stage)).get index
    family.bottom = boundary.bottom ∧ family.right = boundary.right ∧
      family.top = boundary.top ∧ family.left = boundary.left := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(Integral.triangleFamilies.get index stage).bottom_eq,
      ((Original.triangleBoundary (Original.triangleCoefficients stage)).get index).bottom_eq]
    dsimp only
    rw [triangle_coefficients]
  · rw [(Integral.triangleFamilies.get index stage).right_eq,
      ((Original.triangleBoundary (Original.triangleCoefficients stage)).get index).right_eq]
    dsimp only
    rw [triangle_coefficients]
  · rw [(Integral.triangleFamilies.get index stage).top_eq,
      ((Original.triangleBoundary (Original.triangleCoefficients stage)).get index).top_eq]
    dsimp only
    rw [triangle_coefficients]
  · rw [(Integral.triangleFamilies.get index stage).left_eq,
      ((Original.triangleBoundary (Original.triangleCoefficients stage)).get index).left_eq]
    dsimp only
    rw [triangle_coefficients]

/-- The actual cap family and dissection restrictions agree on all four sides. -/
public theorem cap_family (stage : Nat) :
    let family := Integral.capFamily stage
    let boundary := Original.capBoundary stage
    family.bottom = boundary.bottom ∧ family.right = boundary.right ∧
      family.top = boundary.top ∧ family.left = boundary.left := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(Integral.capFamily stage).bottom_eq, (Original.capBoundary stage).bottom_eq]
    rfl
  · rw [(Integral.capFamily stage).right_eq, (Original.capBoundary stage).right_eq]
    rfl
  · rw [(Integral.capFamily stage).top_eq, (Original.capBoundary stage).top_eq]
    rfl
  · rw [(Integral.capFamily stage).left_eq, (Original.capBoundary stage).left_eq]
    rfl

/-- The original saved triangle sample reads the same finite dissection moment. -/
public theorem triangle_sample (index : Quadrant) (stage : Nat) :
    (Integral.trianglePrograms.get index).approximation.sample stage =
      (⟨Sparse.rectangleIntegral Box.unit
        (PolynomialForm.exterior ((Original.triangleCoefficients stage).get index)), 0⟩ : Canonical) := by
  have sample := (Integral.triangle_integrates index).sample_moment stage
  change (Integral.trianglePrograms.get index).approximation.sample stage =
    (⟨Sparse.rectangleIntegral Box.unit
      (PolynomialForm.exterior (Triangle.Integral.coefficients (Integral.triangleExpressions.get index) stage)),
      0⟩ : Canonical) at sample
  rw [triangle_coefficients] at sample
  exact sample

/-- The original saved cap sample reads the same finite dissection moment. -/
public theorem cap_sample (index : Quadrant) (stage : Nat) :
    (Integral.capPrograms.get index).approximation.sample stage =
      (⟨Sparse.rectangleIntegral Box.unit (Original.capTarget stage), 0⟩ : Canonical) := by
  exact (Integral.cap_integrates index).sample_moment stage

/-- Each actual saved program pair sews to the same outer test used by the retained period word. -/
public theorem program_samples_sew (index : Quadrant) (stage : Nat) :
    (Integral.trianglePrograms.get index).approximation.sample stage +
        (Integral.capPrograms.get index).approximation.sample stage =
      Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral
        (Original.capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩ := by
  rw [Integral.program_samples_sew]
  change (PolynomialSegment.ofRationalInterval (Integral.capFamily stage).right ⟨0, 0⟩ ⟨1, 0⟩).integralSample = _
  rw [PolynomialSegment.ofRationalInterval_sample, (cap_family stage).2.1]

/-- The original eight saved program samples obey the original two-period finite bound.

This comparison reads the real parts of the actual saved samples and the same
retained outer test. It does not assert a physical region integral.
-/
public theorem curvature_period_bound (stage : Nat) :
    (sumFin (fun face : Fin 8 =>
        ((Integral.trianglePrograms.get (Cells.quadrant face)).approximation.sample stage).re +
        ((Integral.capPrograms.get (Cells.quadrant face)).approximation.sample stage).re) -
      2 * sumFin (fun _ : Quadrant =>
        (Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral
          (Original.capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) := by
  have same : (sumFin (fun face : Fin 8 =>
      ((Integral.trianglePrograms.get (Cells.quadrant face)).approximation.sample stage).re +
        ((Integral.capPrograms.get (Cells.quadrant face)).approximation.sample stage).re)) =
      sumFin (fun face : Fin 8 => Sparse.rectangleIntegral Box.unit (Original.triangleTarget stage face) +
        Sparse.rectangleIntegral Box.unit (Original.capTarget stage)) := by
    apply sumFin_congr
    intro face
    rw [triangle_sample, cap_sample]
    rfl
  rw [same]
  exact Original.curvature_period_bound stage

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.ProgramComparison
