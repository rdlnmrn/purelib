module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideSewing
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideComparison
-- Keep the original refined occurrence fold unchanged.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideRefinement
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Geometry.Rational.Box.Boundary.Curve.Request

/-! # Paid comparison of the original Cartesian tag word to the sewn overlay -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Map (map_map)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (flatMap_sum sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)

/-- Read both actual tag schedules on every original Cartesian side before reciprocal overlay cancellation. -/
public def sewingRetagAllowance (sides : List Occurrence) (depth overlayDepth : Nat)
    (coefficient : Axis → Canonical → Rational) : Rational :=
  (sides.map fun row => Fraction.abs (row.2.flux depth coefficient -
    ((row.2.refined sides).map fun piece => piece.flux overlayDepth coefficient).sum)).sum

/-- The sum of actual per-side retag errors pays the change to the exposed sewn Cartesian boundary.

Each original signed occurrence is compared to its own exact refined
pieces before any reciprocal pair cancels. The output keeps every
exposed original face piece, including a genuinely unresolved exterior.
-/
public theorem flux_sub_sewn_le (sides : List Occurrence) (depth overlayDepth : Nat)
    (coefficient : Axis → Canonical → Rational) :
    Fraction.abs (fluxSum sides depth coefficient - fluxSum (sew sides).exposed overlayDepth coefficient) ≤
      sewingRetagAllowance sides depth overlayDepth coefficient := by
  let first (row : Occurrence) := row.2.flux depth coefficient
  let last (row : Occurrence) := ((row.2.refined sides).map fun fragment => fragment.flux overlayDepth coefficient).sum
  let expand (row : Occurrence) : List Occurrence := (row.2.refined sides).map (fun part => ⟨row.1, part⟩)
  have flattened : fluxSum (refineAll sides) overlayDepth coefficient = (sides.map last).sum := by
    unfold fluxSum refineAll
    change ((sides.flatMap expand).map fun row => row.2.flux overlayDepth coefficient).sum = _
    rw [flatMap_sum]
    apply sum_congr
    intro row _
    unfold expand last
    rw [map_map]
    rfl
  rw [← (sew sides).flux_eq_exposed overlayDepth coefficient, flattened]
  exact sum_sub_le first last (fun row => Fraction.abs (first row - last row)) sides (fun _ _ => le_rfl)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide
