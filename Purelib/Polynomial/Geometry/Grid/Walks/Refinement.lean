module

public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Data.List.Append

/-! Dyadic coordinate words refine the same original grid edges, preserving
signed order, append, reversal and the original monotone axis payloads. -/

public section

namespace Purelib.Polynomial.Geometry.Grid.Walks

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- Refine one retained oriented grid edge into its literal native dyadic coordinate word. -/
@[expose] def Edge.refinedKeys (depth : Nat) : {first last : Canonical} →
    Edge grid first last → List PreparedBoxBoundary.Edge
  | _, _, .horizontal interval _member line _onAxis =>
      PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate line.coordinate
  | _, _, .vertical interval _member line _onAxis =>
      PreparedBoxBoundary.verticalEdges depth line.coordinate interval.lower.coordinate interval.upper.coordinate
  | _, _, .reverse edge => PreparedBoxBoundary.reverseEdges (edge.refinedKeys depth)

/-- Refine a supplied original grid walk in its exact retained signed edge order. -/
@[expose] def Walk.refinedKeys (depth : Nat) : {first last : Canonical} →
    Walk grid first last → List PreparedBoxBoundary.Edge
  | _, _, .nil _point => []
  | _, _, .cons edge tail => edge.refinedKeys depth ++ tail.refinedKeys depth

namespace Walk

/-- Refining appended original walks concatenates their same dyadic coordinate words. -/
theorem refinedKeys_append (depth : Nat) : {first middle last : Canonical} →
    (before : Walk grid first middle) → (after : Walk grid middle last) →
      (before.append after).refinedKeys depth = before.refinedKeys depth ++ after.refinedKeys depth
  | _, _, _, .nil _point, after => rfl
  | _, _, _, .cons edge tail, after => by
      change edge.refinedKeys depth ++ (tail.append after).refinedKeys depth =
        (edge.refinedKeys depth ++ tail.refinedKeys depth) ++ after.refinedKeys depth
      exact (congrArg (List.append (edge.refinedKeys depth)) (refinedKeys_append depth tail after)).trans
        (Append.append_assoc _ _ _).symm

/-- Refining an original reversal accumulator reverses the same whole key word before its retained suffix. -/
theorem refinedKeys_reverseOnto (depth : Nat) : {first middle last : Canonical} →
    (before : Walk grid first middle) → (after : Walk grid first last) →
      (before.reverseOnto after).refinedKeys depth =
        PreparedBoxBoundary.reverseEdges (before.refinedKeys depth) ++ after.refinedKeys depth
  | _, _, _, .nil _point, after => rfl
  | _, _, _, .cons edge tail, after => by
      have original := refinedKeys_reverseOnto depth tail (.cons (.reverse edge) after)
      exact original.trans ((Append.append_assoc _ _ _).symm.trans
        (congrArg (fun keys => keys ++ after.refinedKeys depth)
          (PreparedBoxBoundary.reverseEdges_append (edge.refinedKeys depth) (tail.refinedKeys depth)).symm))

/-- Refining a reversed original walk reverses both order and orientation of the same complete key word. -/
theorem refinedKeys_reverse (depth : Nat) {first last : Canonical} (walk : Walk grid first last) :
    walk.reverse.refinedKeys depth = PreparedBoxBoundary.reverseEdges (walk.refinedKeys depth) :=
  (refinedKeys_reverseOnto depth walk (.nil first)).trans (Append.append_nil _)

/-- Transporting original endpoint indices preserves the same complete dyadic key word. -/
theorem refinedKeys_castEndpoints (depth : Nat) {first last before after : Canonical}
    (walk : Walk grid first last) (firstEqual : first = before) (lastEqual : last = after) :
    (walk.castEndpoints firstEqual lastEqual).refinedKeys depth = walk.refinedKeys depth := by
  cases firstEqual
  cases lastEqual
  rfl

/-- A retained increasing horizontal walk refines its original adjacent intervals without changing their order. -/
theorem refinedKeys_horizontalIncreasing (depth : Nat)
    (line : ClearGrid.HorizontalLine polynomial ambient) (member : line ∈ grid.horizontal) :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk grid.xIntervals first last) →
      (horizontalIncreasing line member walk).refinedKeys depth = walk.edges.flatMap
        (fun interval => PreparedBoxBoundary.horizontalEdges depth
          interval.lower.coordinate interval.upper.coordinate line.coordinate)
  | _, _, .nil _point => rfl
  | _, _, .cons interval _included tail =>
      congrArg (List.append (PreparedBoxBoundary.horizontalEdges depth
        interval.lower.coordinate interval.upper.coordinate line.coordinate))
          (refinedKeys_horizontalIncreasing depth line member tail)

/-- A retained increasing vertical walk refines its original adjacent intervals without changing their order. -/
theorem refinedKeys_verticalIncreasing (depth : Nat)
    (line : ClearGrid.VerticalLine polynomial ambient) (member : line ∈ grid.vertical) :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk grid.yIntervals first last) →
      (verticalIncreasing line member walk).refinedKeys depth = walk.edges.flatMap
        (fun interval => PreparedBoxBoundary.verticalEdges depth line.coordinate
          interval.lower.coordinate interval.upper.coordinate)
  | _, _, .nil _point => rfl
  | _, _, .cons interval _included tail =>
      congrArg (List.append (PreparedBoxBoundary.verticalEdges depth line.coordinate
        interval.lower.coordinate interval.upper.coordinate))
          (refinedKeys_verticalIncreasing depth line member tail)

end Walk

end Purelib.Polynomial.Geometry.Grid.Walks
