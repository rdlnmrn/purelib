module

import Purelib.Geometry.Triangles.InteriorPoint.Edge

/-! Ordinary-import regressions for strict points of bounded edge children. -/

namespace TestPurelib.Geometry.TriangleInteriorPointEdge

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.InteriorPoint

/-- The first original vertex. -/
private def a : Point Rational := ⟨0, 0⟩
/-- The second original vertex. -/
private def b : Point Rational := ⟨2, 0⟩
/-- The third original vertex. -/
private def c : Point Rational := ⟨0, 2⟩
/-- The exact midpoint of the first edge. -/
private def midpoint : Point Rational := ⟨1, 0⟩

/-- A strict point in the first midpoint child. -/
private def firstMid : InteriorPoint a midpoint c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- A strict point in the second midpoint child. -/
private def secondMid : InteriorPoint midpoint b c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- The midpoint is the retained affine interpolation. -/
private theorem middle_eq : midpoint = Affine.affineCombination (1 - 1 / 2) a (1 / 2) b := by decide

/-- Both strictly interior split children transport their exact points and coefficients. -/
example : (edgeFirstParent (1 / 2) (by decide) (by decide) middle_eq firstMid).point = firstMid.point ∧
    (edgeFirstParent (1 / 2) (by decide) (by decide) middle_eq firstMid).secondWeight = 1 / 8 ∧
    (edgeSecondParent (1 / 2) (by decide) (by decide) middle_eq secondMid).point = secondMid.point ∧
    (edgeSecondParent (1 / 2) (by decide) (by decide) middle_eq secondMid).firstWeight = 1 / 8 := by
  constructor
  · exact (edgeFirstParent_readback (1 / 2) (by decide) (by decide) middle_eq firstMid).1
  · constructor
    · exact (edgeFirstParent_readback (1 / 2) (by decide) (by decide) middle_eq firstMid).2.2.1.trans (by decide)
    · constructor
      · exact (edgeSecondParent_readback (1 / 2) (by decide) (by decide) middle_eq secondMid).1
      · exact (edgeSecondParent_readback (1 / 2) (by decide) (by decide) middle_eq secondMid).2.1.trans (by decide)

/-- The midpoint's two genuine strict children have distinct points. -/
example : firstMid.point ≠ secondMid.point :=
  edgeChildren_disjoint (1 / 2) (by decide) (by decide) middle_eq firstMid secondMid (by decide)

/-- A strict barycentric witness in the initial collapsed child. -/
private def startCollapsed : InteriorPoint a a c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- A strict witness in the initial whole child. -/
private def startWhole : InteriorPoint a b c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- At the initial endpoint, the collapsed child still has positive coordinate weights. -/
example : startCollapsed.secondWeight = 1 / 4 ∧ startCollapsed.point = ⟨0, 1⟩ := by
  constructor <;> decide

/-- The initial collapsed and whole children are disjoint in their strict witnesses. -/
example : startCollapsed.point ≠ startWhole.point :=
  edgeChildren_disjoint 0 (by decide) (by decide) (by decide) startCollapsed startWhole (by decide)

/-- A strict witness in the final whole child. -/
private def finishWhole : InteriorPoint a b c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- A strict barycentric witness in the final collapsed child. -/
private def finishCollapsed : InteriorPoint b b c :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- At the final endpoint, the other collapsed child retains strict coordinates. -/
example : finishCollapsed.firstWeight = 1 / 4 ∧ finishCollapsed.point = ⟨1, 1⟩ := by
  constructor <;> decide

/-- The final whole and collapsed children are disjoint in their strict witnesses. -/
example : finishWhole.point ≠ finishCollapsed.point :=
  edgeChildren_disjoint 1 (by decide) (by decide) (by decide) finishWhole finishCollapsed (by decide)

/-- Endpoint transport applies to the surviving whole child on each side. -/
example : (edgeSecondParent (a := a) 0 (by decide) (by decide) (by decide) startWhole).point = startWhole.point ∧
    (edgeFirstParent (b := b) 1 (by decide) (by decide) (by decide) finishWhole).point = finishWhole.point :=
  ⟨(edgeSecondParent_readback (a := a) 0 (by decide) (by decide) (by decide) startWhole).1,
    (edgeFirstParent_readback (b := b) 1 (by decide) (by decide) (by decide) finishWhole).1⟩

end TestPurelib.Geometry.TriangleInteriorPointEdge
