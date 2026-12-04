module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
public import Purelib.Geometry.Rational.Box.Content
-- The signed fan identities preserve the literal corner displacements and periods.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exact cancellation on the anchored fan of an original graph rectangle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Add one directed contribution for each successive side of the original four vertices. -/
@[expose] public def around (read : Point Rational → Point Rational → Rational)
    (a b c d : Point Rational) : Rational :=
  read a b + read b c + read c d + read d a

/-- All four spokes cancel exactly, with unchanged endpoint tags in each opposite reading. -/
public theorem around_triangleBoundaryPeriod (grid : Quadrature) (anchor a b c d : Point Rational) :
    around (triangleBoundaryPeriod grid anchor) a b c d = around (chordPeriod grid) a b c d := by
  unfold around triangleBoundaryPeriod
  rw [chordPeriod_reverse grid anchor a, chordPeriod_reverse grid anchor b,
    chordPeriod_reverse grid anchor c, chordPeriod_reverse grid anchor d]
  ring1

/-- The signed areas of a rectangular fan sum to the original content at every common tag. -/
public theorem around_signedTriangleArea_rectangle (box : Box) (anchor : Point Rational) :
    around (signedTriangleArea anchor)
      ⟨box.xLower, box.yLower⟩ ⟨box.xUpper, box.yLower⟩
      ⟨box.xUpper, box.yUpper⟩ ⟨box.xLower, box.yUpper⟩ = Box.Content.boxContent box := by
  dsimp only [around, signedTriangleArea, Point.Vector.displacement, positionDeterminant, Box.Content.boxContent,
    Box.widthX, Box.widthY]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (box.xUpper - box.xLower) * (box.yUpper - box.yLower) * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel _ (by decide +kernel), Fraction.Field.mul_one_direct]

variable {equation : Sparse Rational 3} {space : Space.Box} {normal : Fin 3}
  {derivatives : DerivativeRanges equation space}

set_option genInjectivity false in
/-- The four directed ambient tags projecting to the same original rectangle's exact corners. -/
public structure RectangleCorners (patch : Patch equation space normal) (box : Box) where
  /-- The ambient tag over the lower left. -/
  a : Fin 3 → Rational
  /-- The ambient tag over the lower right. -/
  b : Fin 3 → Rational
  /-- The ambient tag over the upper right. -/
  c : Fin 3 → Rational
  /-- The ambient tag over the upper left. -/
  d : Fin 3 → Rational
  /-- The original first projection. -/
  projectA : patch.project a = ⟨box.xLower, box.yLower⟩
  /-- The original second projection. -/
  projectB : patch.project b = ⟨box.xUpper, box.yLower⟩
  /-- The original third projection. -/
  projectC : patch.project c = ⟨box.xUpper, box.yUpper⟩
  /-- The original fourth projection. -/
  projectD : patch.project d = ⟨box.xLower, box.yUpper⟩

namespace RectangleCorners

variable {patch : Patch equation space normal} {box : Box}

/-- Keep directed corner occurrences while their common input tags are re-read by a scalar expression. -/
@[expose] public def reading (corners : RectangleCorners patch box)
    (read : (Fin 3 → Rational) → (Fin 3 → Rational) → Rational) : Rational :=
  read corners.a corners.b + read corners.b corners.c + read corners.c corners.d + read corners.d corners.a

/-- The real retained rectangle's four slope chords and its original tagged Gaussian area have a bounded sum.

Every triangle uses the same original ambient tag and auxiliary grid.
Its exact source area contributes to the original rectangle content,
and its two shared spoke terms cancel against the same opposite tags.
-/
public theorem boundaryPeriod_add_fullTurn_le (corners : RectangleCorners patch box) (jet : PolynomialJet derivatives)
    (grid : Quadrature) (anchor : Fin 3 → Rational)
    (regular : (PolynomialJet.gradient derivatives normal anchor).s ≠ 0) :
    let slope := slopeTag derivatives normal
    Fraction.abs (corners.reading (fun first last => chordPeriod grid (slope first) (slope last)) +
      Box.Content.boxContent box * jet.fullTurnValue normal grid anchor) ≤
      corners.reading (triangleGreenAllowance patch jet grid anchor) := by
  let slope := slopeTag derivatives normal
  let curvature := jet.fullTurnValue normal grid anchor
  let area := signedTriangleArea (patch.project anchor)
  let boundary := triangleBoundaryPeriod grid (slope anchor)
  let fee := triangleGreenAllowance patch jet grid anchor
  have localPaid (first last : Fin 3 → Rational) :
      Fraction.abs (boundary (slope first) (slope last) +
        area (patch.project first) (patch.project last) * curvature) ≤ fee first last :=
    triangleBoundaryPeriod_add_fullTurn_le patch jet grid anchor first last regular
  have a := localPaid corners.a corners.b
  have b := localPaid corners.b corners.c
  have c := localPaid corners.c corners.d
  have d := localPaid corners.d corners.a
  let contribution first last := boundary (slope first) (slope last) +
    area (patch.project first) (patch.project last) * curvature
  have same : corners.reading contribution =
      corners.reading (fun first last => chordPeriod grid (slope first) (slope last)) +
        Box.Content.boxContent box * curvature := by
    calc
      _ = around boundary (slope corners.a) (slope corners.b) (slope corners.c) (slope corners.d) +
          around area (patch.project corners.a) (patch.project corners.b)
            (patch.project corners.c) (patch.project corners.d) * curvature := by
        dsimp only [reading, around, contribution]
        ring1
      _ = _ := by
        rw [around_triangleBoundaryPeriod]
        rw [corners.projectA, corners.projectB, corners.projectC, corners.projectD,
          around_signedTriangleArea_rectangle]
        rfl
  change Fraction.abs (_ + _ * curvature) ≤ _
  rw [← same]
  unfold reading
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct a b)) c)) d)

end RectangleCorners
end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
