module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original rational triangle/cap dissection and shared chord banks

The executable region choice retains one of the original certified inverse
parameter owners. Its readback consumes both supplied original maps rather
than constructing replacements. The actual common chord has the same
point, directed tangent and primitive coefficient in the two supplied map
banks, including its endpoints. Integration is a separate comparison.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant} {triangleMap capMap : RationalMap}

/-- The original region choice retains either its original triangle parameters or original cap parameters. -/
abbrev Parameters (boundaries : Boundaries) (index : Quadrant) (original : Point Rational) :=
  Sum (Triangle.Radial.Parameters index original) (Cap.Parameters boundaries index original)

namespace Parameters

/-- Choose the original triangle first and otherwise compute the original cap inverse for the same sector point.

The decision uses the actual rational triangle predicate. Each successful
branch stores its same original inverse parameters, region membership and
point equation; the shared chord is assigned to the triangle branch.
-/
@[expose] def ofPoint (boundaries : Boundaries) (index : Quadrant) (original : Point Rational)
    (inside : Sector.Contains index original) : Parameters boundaries index original :=
  if triangle : Triangle.Contains index original then
    .inl (Triangle.Radial.Parameters.ofPoint index original triangle)
  else
    .inr (Cap.Parameters.ofPoint boundaries index original
      ((Cap.sector_cover index original inside).resolve_left triangle))

/-- Read the same stored inverse point from the retained original region choice. -/
@[expose] def point {original : Point Rational} (parameters : Parameters boundaries index original) : Point Rational :=
  match parameters with
  | .inl triangle => triangle.val
  | .inr cap => cap.val

/-- Both original inverse owners retain actual coordinates in the same closed unit parameter square. -/
theorem bounds {original : Point Rational} (parameters : Parameters boundaries index original) :
    0 ≤ parameters.point.x ∧ parameters.point.x ≤ 1 ∧ 0 ≤ parameters.point.y ∧ parameters.point.y ≤ 1 := by
  cases parameters with
  | inl triangle => exact ⟨triangle.property.2.1, triangle.property.2.2.1,
      triangle.property.2.2.2.1, triangle.property.2.2.2.2.1⟩
  | inr cap => exact ⟨cap.property.2.1, cap.property.2.2.1, cap.property.2.2.2.1, cap.property.2.2.2.2.1⟩

/-- Read the chosen original inverse through the same supplied original triangle or cap map. -/
@[expose] def mapPoint {original : Point Rational} (parameters : Parameters boundaries index original)
    (triangleMap capMap : RationalMap) : Point Rational :=
  match parameters with
  | .inl triangle => triangleMap.eval triangle.val
  | .inr cap => capMap.eval cap.val

/-- The retained region choice recovers the original point through its actual supplied map owner. -/
theorem mapPoint_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : triangleMap = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared) {original : Point Rational}
    (parameters : Parameters boundaries index original) : parameters.mapPoint triangleMap capMap = original := by
  cases parameters with
  | inl triangle =>
      change triangleMap.eval triangle.val = original
      rewrite [triangle_eq, Triangle.Radial.Map.eval]
      exact triangle.property.2.2.2.2.2
  | inr cap =>
      change capMap.eval cap.val = original
      rewrite [cap_eq, Cap.Map.eval]
      exact cap.property.2.2.2.2.2

/-- The original target dissection parameters cover the native triangle through the same two inverse-chart regions.

The supplied parameter object keeps its original triangle/cap branch,
point and bounds. Actual original target-map factories recover the forward
image; the two source-region factories and the genuine inverse recover the
same native point without an area or source-output equality.
-/
theorem preimage_eq (index : Quadrant) (boundaries : Boundaries)
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    {targetTriangle targetCap sourceTriangle sourceCap : RationalMap}
    (triangleOriginal : targetTriangle = Triangle.Radial.Map.ofQuadrant index)
    (capOriginal : targetCap = Cap.Map.ofPrepared prepared)
    (sourceTriangleOriginal : sourceTriangle = (Triangle.fromSector index).compose targetTriangle)
    (sourceCapOriginal : sourceCap = (Triangle.fromSector index).compose targetCap)
    (point : Point Rational) (inside : Triangle.Contains index point)
    (parameters : Parameters boundaries index ((Triangle.toSector index).eval point)) :
    Box.unit.Contains ⟨parameters.point.x, parameters.point.y⟩ ∧
      parameters.mapPoint sourceTriangle sourceCap = point := by
  have bounds := parameters.bounds
  have image := parameters.mapPoint_eq prepared triangleOriginal capOriginal
  have targetInside := Triangle.toSector_contains index point inside
  have sourceImage : parameters.mapPoint sourceTriangle sourceCap =
      (Triangle.fromSector index).eval (parameters.mapPoint targetTriangle targetCap) := by
    cases parameters with
    | inl triangle =>
        change targetTriangle.eval triangle.val = (Triangle.toSector index).eval point at image
        change sourceTriangle.eval triangle.val = (Triangle.fromSector index).eval (targetTriangle.eval triangle.val)
        have targetDefined : targetTriangle.Defined triangle.val := by
          cases triangleOriginal
          exact Triangle.Radial.Map.defined index _
        have inverseDefined := Triangle.fromSector_defined index (targetTriangle.eval triangle.val)
          (Eq.mpr (congrArg (Sector.Contains index) image) targetInside)
        cases sourceTriangleOriginal
        exact RationalMap.compose_eval _ _ _ targetDefined inverseDefined
    | inr cap =>
        change targetCap.eval cap.val = (Triangle.toSector index).eval point at image
        change sourceCap.eval cap.val = (Triangle.fromSector index).eval (targetCap.eval cap.val)
        have targetDefined : targetCap.Defined cap.val := by
          cases capOriginal
          exact Cap.Map.defined prepared _
        have inverseDefined := Triangle.fromSector_defined index (targetCap.eval cap.val)
          (Eq.mpr (congrArg (Sector.Contains index) image) targetInside)
        cases sourceCapOriginal
        exact RationalMap.compose_eval _ _ _ targetDefined inverseDefined
  refine ⟨⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2⟩, ?_⟩
  exact sourceImage.trans
    ((congrArg (fun value => (Triangle.fromSector index).eval value) image).trans
      (Triangle.fromSector_toSector index point inside))

end Parameters

/-- Both original supplied maps read the same actual shared chord point at the same original chord parameter. -/
theorem chord_points (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : triangleMap = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared) (time : Rational) :
    triangleMap.eval ⟨1, time⟩ = capMap.eval ⟨time, 1⟩ := by
  rewrite [triangle_eq, cap_eq, Triangle.Radial.Map.eval, Cap.Map.eval]
  exact Triangle.Radial.chord_agreement boundaries index time

/-- The same original first-partial banks read the actual common directed chord displacement. -/
theorem chord_tangents (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : triangleMap = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions triangleMap) (capExpressions : RationalMap.Expressions capMap)
    (time : Rational) :
    (⟨((triangleExpressions.first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
      ((triangleExpressions.first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ : Point Rational) =
      ⟨((capExpressions.first.get 0).get 0).eval (Point.environment ⟨time, 1⟩),
        ((capExpressions.first.get 0).get 1).eval (Point.environment ⟨time, 1⟩)⟩ := by
  cases triangle_eq
  cases cap_eq
  rewrite [triangleExpressions.first_eq, triangleExpressions.first_eq,
    capExpressions.first_eq, capExpressions.first_eq, Point.environment_zero, Point.environment_one]
  have first := Triangle.Radial.Map.time_partial index (⟨1, time⟩ : Point Rational)
  have second := Cap.Map.scale_partial prepared (⟨time, 1⟩ : Point Rational)
  have common : Point.Vector.scale 1
      (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) =
      Cap.Differential.scalePartial prepared 1 := by
    dsimp only [Cap.Differential.scalePartial]
    rewrite [Radial.arcPoint_eq, (boundaries.arc_endpoints index).2]
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
  exact first.trans (common.trans second.symm)

/-- Both supplied original primitive banks have their genuine denominator domains at the actual shared chord. -/
theorem chord_domains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : triangleMap = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions triangleMap) (capExpressions : RationalMap.Expressions capMap)
    (triangleBank capBank : VectorData (RationalFunction 2) 2)
    (triangleBank_eq : triangleBank = Primitive.Pullback.coefficients triangleExpressions)
    (capBank_eq : capBank = Primitive.Pullback.coefficients capExpressions) (time : Rational) :
    (triangleBank 1).Defined (Point.environment ⟨1, time⟩) ∧
      (capBank 0).Defined (Point.environment ⟨time, 1⟩) := by
  cases triangle_eq
  cases cap_eq
  rewrite [triangleBank_eq, capBank_eq]
  exact ⟨Primitive.Pullback.coefficients_defined triangleExpressions _ (Triangle.Radial.Map.defined index _) 1,
    Primitive.Pullback.coefficients_defined capExpressions _ (Cap.Map.defined prepared _) 0⟩

/-- The same supplied original primitive banks read identical directed coefficients on their actual common chord. -/
theorem chord_coefficients (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (triangle_eq : triangleMap = Triangle.Radial.Map.ofQuadrant index)
    (cap_eq : capMap = Cap.Map.ofPrepared prepared)
    (triangleExpressions : RationalMap.Expressions triangleMap) (capExpressions : RationalMap.Expressions capMap)
    (triangleBank capBank : VectorData (RationalFunction 2) 2)
    (triangleBank_eq : triangleBank = Primitive.Pullback.coefficients triangleExpressions)
    (capBank_eq : capBank = Primitive.Pullback.coefficients capExpressions) (time : Rational) :
    (triangleBank 1).eval (Point.environment ⟨1, time⟩) = (capBank 0).eval (Point.environment ⟨time, 1⟩) := by
  have triangleDomain : triangleMap.Defined (⟨1, time⟩ : Point Rational) := by
    rewrite [triangle_eq]
    exact Triangle.Radial.Map.defined index _
  have capDomain : capMap.Defined (⟨time, 1⟩ : Point Rational) := by
    rewrite [cap_eq]
    exact Cap.Map.defined prepared _
  rewrite [triangleBank_eq, capBank_eq,
    Primitive.Pullback.coefficients_eval triangleExpressions _ triangleDomain 1,
    Primitive.Pullback.coefficients_eval capExpressions _ capDomain 0,
    chord_points prepared triangle_eq cap_eq time,
    chord_tangents prepared triangle_eq cap_eq triangleExpressions capExpressions time]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
