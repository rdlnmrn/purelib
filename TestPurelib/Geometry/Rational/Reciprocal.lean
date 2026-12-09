module

import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Neighborhood.Reciprocal
import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine.ReciprocalRadial.Parameters
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
meta import Purelib.Geometry.Rational.Box.Square.Reciprocal
meta import Purelib.Geometry.Rational.Affine.ReciprocalRadial.Parameters
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Actual square-cap and reciprocal-fan selections

The same four source corners and fifth apex supply one retained exterior
word and opposite fan. Scalar checks exercise the zero apex, an axis and
a boundary tie through the public small-square constructor.
-/

namespace TestPurelib.Geometry.Rational.Reciprocal

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing

/-- Embed the same four ordered source-corner labels before the fifth apex. -/
private def labels (index : Fin 4) : Fin 5 :=
  ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

/-- The fifth vertex is the shared infinity apex. -/
private def apex : Fin 5 := 4

/-- Retain the actual original square boundary under those same labels. -/
private def word : List (Stokes.OrientedEdge 5) :=
  Square.cap.boundary.map (VertexSewing.OrientedEdge.map labels)

/-- Retain the original opposite fan on that same word. -/
private def fan : List (Stokes.OrientedTriangle 5) := BoundaryCaps.fan apex word

/-- Read each retained source corner; the apex has no finite source displacement. -/
private def coordinates (index : Fin 5) : Canonical :=
  if inside : index.val < 4 then Square.corner 1 ⟨index.val, inside⟩ else 0

/-- The source-coordinate map retains every original bounded square corner. -/
private theorem source_read (index : Fin 4) : coordinates (labels index) = Square.corner 1 index := by
  dsimp only [coordinates, labels]
  rw [dite_eq_left index.isLt]

/-- Select an actual fan occurrence from one original small-square face program.

The caller supplies only the original two unit clocks. The public constructor
derives their containment and retains the same saved word, fan and coordinates.
-/
private def atSmall (half : Fin 2) (times : {value : Rational × Rational //
    (0 ≤ value.1 ∧ value.1 ≤ 1) ∧ (0 ≤ value.2 ∧ value.2 ≤ 1)}) :=
  let radius := Square.reciprocalDomainRadius 1
  let triangle := Square.face half
  let point := Affine.Triangle.point (Square.corner radius triangle.first)
    (Square.corner radius triangle.second) (Square.corner radius triangle.third) times.val.1 times.val.2
  Square.locateSmallSquare 1 (by decide) half times ⟨point, rfl⟩
    labels apex word rfl fan rfl coordinates source_read

/-- The original diagonal clocks reach zero and retain the actual first apex occurrence. -/
private def zeroSelection := atSmall 0 ⟨(1 / 2, 1), by decide⟩

/-- The original upper corner reaches the first tied outward side of the same fan. -/
private def cornerSelection := atSmall 0 ⟨(1, 1), by decide⟩

/-- The original upper-half clocks reach a nonzero imaginary-axis point. -/
private def axisSelection := atSmall 1 ⟨(3 / 4, 1 / 3), by decide⟩

/-- An input outside the small reciprocal region still selects its actual finite square-cap half. -/
private def finiteSelection := Square.locateReciprocal 1 (by decide) (⟨2, 0⟩ : Canonical)
  labels apex word rfl fan rfl coordinates source_read

/-- At centre six a target radius of one sixth pays the corner of a square of half-width two. -/
example : Gaussian.Norm.Basic.normSq ((⟨4, 2⟩ : Canonical)⁻¹ - (6 : Canonical)⁻¹) ≤ (1 / 6 : Rational) ^ 2 :=
  Neighborhood.inverse_distance_of_halfWidth (radius := 2) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The actual radial operator reads the inverse of the midpoint of its original source side. -/
private theorem true_side_midpoint :
    Affine.ReciprocalRadial.point (Square.corner 2 1) (Square.corner 2 2) ⟨1, 1 / 2⟩ =
      (⟨1 / 2, 0⟩ : Canonical) := by decide

/-- Source endpoints whose real coordinates are at least one retain a nonzero source at every unit clock. -/
private theorem source_apart_of_real_bounds (first last : Canonical)
    (firstBound : (1 : Rational) ≤ first.re) (lastBound : (1 : Rational) ≤ last.re)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Affine.ReciprocalRadial.source first last time ≠ 0 := by
  have lower : (1 : Rational) ≤ (Affine.ReciprocalRadial.source first last time).re := by
    change (1 : Rational) ≤ first.re + time * (last.re - first.re)
    exact (Box.coordinate_between
      ⟨firstBound, Rat.Fraction.Order.Basic.le_max_left first.re last.re⟩
      ⟨lastBound, Rat.Fraction.Order.Basic.le_max_right first.re last.re⟩ unit).1
  have positive := (by decide : (0 : Rational) < 1).trans_le lower
  intro vanished
  exact positive.ne' (congrArg Canonical.re vanished)

/-- Execute the original selector and check its returned unit clocks and exact original point reconstruction.

The expected branch is fixed independently for each geometry. Successful
clock values come solely from the actual public selector, without a
second recipe prescribing its transverse or degenerate choices.
-/
private def checkCase (label : String) (first last candidate : Canonical)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → Affine.ReciprocalRadial.source first last time ≠ 0)
    (expectSuccess : Bool) : IO Unit := do
  match Affine.ReciprocalRadial.locate first last candidate apart with
  | .inl selected =>
      unless expectSuccess do
        throw (IO.userError s!"reciprocal radial {label}: an outside point was accepted")
      let clock := selected.val
      unless (0 ≤ clock.re ∧ clock.re ≤ 1) ∧ (0 ≤ clock.im ∧ clock.im ≤ 1) ∧
          Affine.ReciprocalRadial.point first last clock = candidate do
        throw (IO.userError s!"reciprocal radial {label}: actual unit or reconstruction check failed")
  | .inr _ =>
      if expectSuccess then
        throw (IO.userError s!"reciprocal radial {label}: a contained point was rejected")
      else pure ()

/-- Execute fixed apex, transverse, real-collinear, stationary and excluded reciprocal-map requests. -/
def check : IO Unit := do
  unless zeroSelection.sourceSide = none ∧ zeroSelection.position.val = 0 ∧
      zeroSelection.parameters.1 = 0 ∧ zeroSelection.parameters.2 = 0 do
    throw (IO.userError "square reciprocal zeroSelection mismatch")
  unless cornerSelection.sourceSide = some 0 ∧ cornerSelection.position.val = 0 ∧
      cornerSelection.parameters.1 = 1 ∧ cornerSelection.parameters.2 = 0 do
    throw (IO.userError "square reciprocal cornerSelection mismatch")
  unless axisSelection.sourceSide = some 0 ∧ axisSelection.position.val = 0 ∧
      axisSelection.parameters.1 = 1 / 4 ∧ axisSelection.parameters.2 = 1 / 2 do
    throw (IO.userError "square reciprocal axisSelection mismatch")
  let finiteBranch := match finiteSelection with
    | .inl original => some original.val.1.val
    | .inr _ => none
  unless finiteBranch = some 0 do
    throw (IO.userError "square reciprocal finiteSelection mismatch")
  let first : Canonical := ⟨1, 1⟩
  let last : Canonical := ⟨1, -1⟩
  let apart := source_apart_of_real_bounds first last
    (show (1 : Rational) ≤ 1 by decide) (show (1 : Rational) ≤ 1 by decide)
  checkCase "apex" first last 0 apart true
  checkCase "interior" first last ⟨1 / 2, 0⟩ apart true
  checkCase "outer midpoint" first last 1 apart true
  checkCase "first reciprocal endpoint" first last ⟨1 / 2, -1 / 2⟩ apart true
  checkCase "last reciprocal endpoint" first last ⟨1 / 2, 1 / 2⟩ apart true
  checkCase "beyond outer boundary" first last 2 apart false
  checkCase "opposite ray" first last (-1) apart false
  checkCase "parallel imaginary offset" first last ⟨0, 1⟩ apart false
  let realFirst : Canonical := 1
  let realLast : Canonical := 2
  let realApart := source_apart_of_real_bounds realFirst realLast
    (show (1 : Rational) ≤ 1 by decide) (show (1 : Rational) ≤ 2 by decide)
  checkCase "collinear interior" realFirst realLast ⟨1 / 2, 0⟩ realApart true
  checkCase "collinear outer" realFirst realLast 1 realApart true
  checkCase "collinear beyond" realFirst realLast 2 realApart false
  checkCase "collinear opposite" realFirst realLast ⟨-1 / 2, 0⟩ realApart false
  let stationaryApart := source_apart_of_real_bounds realFirst realFirst
    (show (1 : Rational) ≤ 1 by decide) (show (1 : Rational) ≤ 1 by decide)
  checkCase "stationary interior" realFirst realFirst ⟨1 / 4, 0⟩ stationaryApart true
  checkCase "stationary outer" realFirst realFirst 1 stationaryApart true
  checkCase "stationary beyond" realFirst realFirst 2 stationaryApart false

#eval check

end TestPurelib.Geometry.Rational.Reciprocal
