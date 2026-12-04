module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual primitive terms on original curved-cell seams

The same original boundary curves and supplied quotient-rule derivative
caches determine beta on each original corner occurrence. Both radial
occurrences of every original internal radial edge have zero beta, including
the chart center. The actual incidence cache and its full ambient seam law
remain the geometric owners. No winding condition is imposed on a radial
curve and no region integral is defined here.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Primitive

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- Read beta from the same original boundary point and supplied original derivative cache. -/
@[expose] def value (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner)
    (differential : Differential (boundaryCurve boundaries corner)) (time : Rational) : Rational :=
  let original := differential.tangent time
  Stereographic.Primitive.value (boundaryPoint boundaries corner time) ⟨original.re, original.im⟩

/-- An actual outward radial segment has zero beta with any supplied original derivative cache. -/
theorem segment_out (finish : Canonical) (differential : Differential (Line.segment 0 finish)) (time : Rational) :
    Stereographic.Primitive.value
      ⟨((Line.segment 0 finish).point time).re, ((Line.segment 0 finish).point time).im⟩
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = 0 := by
  have tangent := Line.segment_tangent 0 finish differential time
  have point := Line.segment_point 0 finish time
  have actual := Stereographic.Primitive.Homotopy.value_radial (⟨finish.re, finish.im⟩ : Point Rational) time
  rewrite [Stereographic.Primitive.Homotopy.contract_readback] at actual
  apply Eq.trans (congrArg (fun original : Canonical => Stereographic.Primitive.value
    ⟨((Line.segment 0 finish).point time).re, ((Line.segment 0 finish).point time).im⟩
    ⟨original.re, original.im⟩) tangent)
  rewrite [point, Gaussian.Basic.sub_zero]
  simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
  have coordinates : (⟨0 + time * (finish.re - 0), 0 + time * (finish.im - 0)⟩ : Point Rational) =
      ⟨time * finish.re, time * finish.im⟩ := by apply Point.ext <;> ring1
  rewrite [coordinates]
  exact actual

/-- An actual returning radial segment has zero beta with its actual reversed tangent, including at the center. -/
theorem segment_in (start : Canonical) (differential : Differential (Line.segment start 0)) (time : Rational) :
    Stereographic.Primitive.value
      ⟨((Line.segment start 0).point time).re, ((Line.segment start 0).point time).im⟩
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = 0 := by
  have tangent := Line.segment_tangent start 0 differential time
  apply Eq.trans (congrArg (fun original : Canonical => Stereographic.Primitive.value
    ⟨((Line.segment start 0).point time).re, ((Line.segment start 0).point time).im⟩
    ⟨original.re, original.im⟩) tangent)
  rewrite [Line.segment_point, Stereographic.Primitive.value_readback]
  simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Each actual original radial corner has zero primitive term from its same supplied derivative cache. -/
theorem radial_value (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner)
    (radial : corner.position.val ≠ 1) (differential : Differential (boundaryCurve boundaries corner))
    (time : Rational) : value boundaries corner differential time = 0 := by
  have fromOut (curve : RationalCurve) (same : curve = Line.segment 0 (Sector.base (quadrant corner.face)))
      (original : Differential curve) : Stereographic.Primitive.value
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(original.tangent time).re, (original.tangent time).im⟩ = 0 := by
    cases same
    exact segment_out _ original time
  have fromIn (curve : RationalCurve)
      (same : curve = Line.segment (Sector.base (Purelib.Geometry.Plane.Quadrant.next (quadrant corner.face))) 0)
      (original : Differential curve) : Stereographic.Primitive.value
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(original.tangent time).re, (original.tangent time).im⟩ = 0 := by
    cases same
    exact segment_in _ original time
  have sides : corner.position = 0 ∨ corner.position = 1 ∨ corner.position = 2 := by
    have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
    exact cases corner.position
  rcases sides with zero | one | two
  · exact fromOut _ (by dsimp only [boundaryCurve]; rewrite [zero]; exact boundaries.radial_out_curve _) differential
  · exact False.elim (radial (congrArg Fin.val one))
  · exact fromIn _ (by dsimp only [boundaryCurve]; rewrite [two]; exact boundaries.radial_in_curve _) differential

/-- The original incidence cache pairs every radial internal edge with another actual radial occurrence. -/
theorem seam_radial (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (seamCorner cell false).position.val ≠ 1) : (seamCorner cell true).position.val ≠ 1 := by
  let index : Fin 12 := ⟨cell.val, by rewrite [← Octahedron.cell_counts.2]; exact cell.isLt⟩
  have same : edgeIndex index = cell := Fin.ext rfl
  have actual : ∀ index : Fin 12,
      (seamCorner (edgeIndex index) false).position.val ≠ 1 →
        (seamCorner (edgeIndex index) true).position.val ≠ 1 := by decide
  rewrite [← same]
  exact actual index (same ▸ radial)

/-- Every actual original radial internal seam uses the original affine parameter reversal. -/
theorem seam_parameter (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (seamCorner cell false).position.val ≠ 1) (time : Rational) : seamParameter cell time = 1 - time := by
  dsimp only [seamParameter]
  rewrite [ite_eq_right radial]
  rfl

/-- Both original radial seam terms cancel with their actual reversed parameter direction.

The original incidence occurrences and both supplied differential caches
remain distinct. The same full ambient seam is supplied alongside the zero
primitive sum; its validity includes the original endpoints and center.
-/
theorem seam_cancellation (boundaries : Sector.Boundaries) (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (seamCorner cell false).position.val ≠ 1)
    (first : Differential (boundaryCurve boundaries (seamCorner cell false)))
    (second : Differential (boundaryCurve boundaries (seamCorner cell true)))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    boundaryPosition boundaries (seamCorner cell false) time =
        boundaryPosition boundaries (seamCorner cell true) (seamParameter cell time) ∧
      value boundaries (seamCorner cell false) first time +
        (-1) * value boundaries (seamCorner cell true) second (seamParameter cell time) = 0 := by
  constructor
  · exact seam boundaries cell time lower upper
  · rewrite [radial_value boundaries _ radial first,
      radial_value boundaries _ (seam_radial cell radial) second]
    decide

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Primitive
