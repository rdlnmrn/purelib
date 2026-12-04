module

public import Purelib.Geometry.Triangles.Radial.Strip.Clipping
public import Purelib.Geometry.Surfaces.Atlas.BoxImage.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Comparison of an original radial chart reading across a collapsed side -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary (OnBoxBoundary)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (EdgeClear)

/-- The whole physical predicate recognizes exactly the original radial forward fibers. -/
theorem image_iff (tag : Canonical) :
    image tag ↔ ∃ parameter, Box.unit.Contains (coordinate parameter) ∧ map.Defined parameter ∧
      coordinate (map.eval parameter) = tag := by
  have inside : Box.unit.xLower ≤ (0 : Rational) ∧ (0 : Rational) ≤ Box.unit.xUpper := by decide
  have whole : Box.unit.verticalRight 0 inside = Box.unit := Box.ext rfl rfl rfl rfl
  have exactFiber := regularImage_iff 0 inside tag
  rw [whole] at exactFiber
  constructor
  · intro accepted
    have nonnegative := Arithmetic.add_le_add_direct accepted.1 accepted.2.1
    have lower : 0 ≤ tag.re + tag.im :=
      (show (0 : Rational) = 0 + 0 by ring1).trans_le nonnegative
    exact exactFiber.mp ⟨accepted, lower⟩
  · intro fiber
    exact (exactFiber.mpr fiber).1

/-- The two original child totals read the actual parent mesh at its retained cut. -/
theorem source_total_vertical (expressions : RationalMap.Expressions map) (density : Canonical → Rational)
    (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper)
    {left : Mesh (Box.unit.verticalLeft cut inside)} {right : Mesh (Box.unit.verticalRight cut inside)}
    (leftObserved : Mesh.Observation left (pullbackDensity expressions density))
    (rightObserved : Mesh.Observation right (pullbackDensity expressions density))
    (original : Mesh.Observation (.vertical cut inside left right) (pullbackDensity expressions density)) :
    original.total = leftObserved.total + rightObserved.total := by
  rw [original.total_reading, leftObserved.total_reading, rightObserved.total_reading]
  rfl

/-- The actual radial chart comparison pays both original physical boundary and collapsed-strip readings.

The original source mesh retains its vertical cut, and the original
physical observation retains its independent tag order and cached inverse
outcomes. A covered undefined inverse keeps its typed outcome. The finite
regular-strip error comes from actual clipped triangles and the original
tagged source moment. The collapsed source uses its actual radial
determinant and the physical collar uses the same original tag cache.
-/
theorem retainedReading_error {inverse : RationalMap} {region : Point Rational → Prop}
    (chart : Chart map.eval inverse.eval (fun parameter => parameter.x ≠ 0) region)
    (expressions : RationalMap.Expressions map)
    (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper) (positive : 0 < cut)
    {left : Mesh (Box.unit.verticalLeft cut inside)} {right : Mesh (Box.unit.verticalRight cut inside)}
    (leftObserved : Mesh.Observation left (pullbackDensity expressions (fun _ => 1)))
    (rightObserved : Mesh.Observation right (pullbackDensity expressions (fun _ => 1)))
    (source : Mesh.Observation (.vertical cut inside left right) (pullbackDensity expressions (fun _ => 1)))
    {root : Box} {depth : Nat}
    (target : Mesh.Observation (Mesh.uniform root depth) (fun _ => (1 : Rational)))
    (outcomes : ∀ index : Fin target.samples.length,
      Chart.TagOutcome inverse Box.unit (target.samples.get index).tag.point)
    (trianglesInside : ∀ face ∈ stripTriangles cut, root.Contains face.first ∧ root.Contains face.second ∧
      root.Contains face.third)
    (rootProper : root.Proper)
    (cover : List Box) {sourceMargin targetMargin : Rational}
    (sourceNonnegative : 0 ≤ sourceMargin) (targetNonnegative : 0 ≤ targetMargin)
    (sourceFine : right.Fine (sourceMargin ^ 2))
    (targetFine : (Mesh.uniform root depth).Fine (targetMargin ^ 2))
    (mappedBoundary : ∀ parameter, OnBoxBoundary Box.unit (coordinate parameter) →
      ∃ box ∈ cover, box.Contains (coordinate (map.eval parameter)))
    (clear : ∀ entry ∈ target.samples, Mesh.meetsCover entry.box cover = false →
      (EdgeClear entry.box (scaleTriangle 1) ∧ EdgeClear entry.box (scaleTriangle cut)) ∧
      region (Chart.coordinatePoint entry.tag.point) ∧ inverse.Defined (Chart.coordinatePoint entry.tag.point)) :
    let boundaryContent := (cover.map fun box => boxContent (box.enlarge targetMargin targetNonnegative)).sum
    Fraction.abs (source.total - Chart.retainedImageTotal target inverse Box.unit outcomes) ≤
      3 * sourceMargin * (1 - cut) + boundaryContent * 513 + cut ^ 2 + (cut + 2 * targetMargin) ^ 2 +
        boundaryContent := by
  let regular := (target.mask (regularImage cut)).total
  let collapsed := (target.mask (collapsedImage cut)).total
  let forward := (target.mask image).total
  let actual := Chart.retainedImageTotal target inverse Box.unit outcomes
  let content := (cover.map fun box => boxContent (box.enlarge targetMargin targetNonnegative)).sum
  have unitBound : -(1 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := by decide
  have regularBound := regularStrip_error expressions cut inside positive rightObserved target trianglesInside
    rootProper cover sourceNonnegative targetNonnegative sourceFine targetFine (fun entry saved away =>
      (clear entry saved away).1)
  have sourceBounds := collapsedChild_total_bounds expressions (fun _ => 1) cut inside leftObserved
    (by decide : (0 : Rational) ≤ 1) (fun _ _ => unitBound)
  rw [mul_one] at sourceBounds
  have sourceError : Fraction.abs leftObserved.total ≤ cut ^ 2 :=
    Basic.max_le sourceBounds.2 ((Arithmetic.neg_le_neg_direct sourceBounds.1).trans_eq (by ring1))
  have physicalBounds := collapsedImage_mask_bounds target cut inside.1 targetNonnegative
    (by decide : (0 : Rational) ≤ 1) targetFine (fun entry _ => entry.value_eq.symm ▸ unitBound)
  rw [mul_one] at physicalBounds
  have physicalError : Fraction.abs collapsed ≤ (cut + 2 * targetMargin) ^ 2 :=
    Basic.max_le physicalBounds.2 ((Arithmetic.neg_le_neg_direct physicalBounds.1).trans_eq (by ring1))
  have originalBoundary := Chart.retainedImageTotal_reference_bounds chart target Box.unit outcomes
    (fun parameter strict => strict.1.ne') (fun parameter _ => defined parameter) image image_iff
    cover mappedBoundary targetNonnegative (by decide : (0 : Rational) ≤ 1) targetFine
    (fun entry saved away => (clear entry saved away).2) (fun entry _ => entry.value_eq.symm ▸ unitBound)
  dsimp only at originalBoundary
  rw [mul_one] at originalBoundary
  have inverseError : Fraction.abs (forward - actual) ≤ content := by
    rw [Bounds.Abs.abs_sub_comm_direct]
    exact Basic.max_le originalBoundary.2 ((Arithmetic.neg_le_neg_direct originalBoundary.1).trans_eq (by ring1))
  have sourceRead : source.total = leftObserved.total + rightObserved.total :=
    source_total_vertical expressions (fun _ => 1) cut inside leftObserved rightObserved source
  have targetRead : forward = regular + collapsed := image_mask_total target cut
  change Fraction.abs (source.total - actual) ≤ _
  rw [show source.total - actual = (rightObserved.total - regular) + leftObserved.total +
    (-collapsed) + (forward - actual) by rw [sourceRead, targetRead]; ring1]
  calc
    _ ≤ Fraction.abs ((rightObserved.total - regular) + leftObserved.total + (-collapsed)) +
        Fraction.abs (forward - actual) := Bounds.Abs.abs_add_le_direct _ _
    _ ≤ (Fraction.abs ((rightObserved.total - regular) + leftObserved.total) + Fraction.abs (-collapsed)) +
        Fraction.abs (forward - actual) :=
      Arithmetic.add_le_add_direct (Bounds.Abs.abs_add_le_direct _ _) le_rfl
    _ ≤ (Fraction.abs (rightObserved.total - regular) + Fraction.abs leftObserved.total +
        Fraction.abs collapsed) + Fraction.abs (forward - actual) := by
      rw [Bounds.Abs.abs_neg_direct]
      exact Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Bounds.Abs.abs_add_le_direct _ _) le_rfl) le_rfl
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct regularBound sourceError) physicalError)
      inverseError

end Purelib.Geometry.Triangles.Radial

end
