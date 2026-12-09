module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact winding of a graph-strip boundary from its directed tangent charts. -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

set_option genInjectivity false in
/-- A directed tangent in the normalized chart of either graph or vertical side. -/
inductive TangentRay (K : Type) where
  /-- A graph directed towards increasing horizontal coordinate. -/
  | right (slope : K)
  /-- The upward ray of the right side. -/
  | up
  /-- A graph directed towards decreasing horizontal coordinate. -/
  | left (slope : K)
  /-- The downward ray of the left side. -/
  | down

constructive_injectivity TangentRay

namespace TangentRay

/-- The actual normalized plane coordinates, retaining the original slope on each graph. -/
@[expose] def coordinates [CommRing K] : TangentRay K → Pair K 1
  | .right slope => ⟨1, slope⟩
  | .up => ⟨0, 1⟩
  | .left slope => ⟨-1, -slope⟩
  | .down => ⟨0, -1⟩

/-- The horizontal component of the straight connector between the two original tangent rays. -/
@[expose] def connectorAbscissa [CommRing K] (first last : TangentRay K) (time : K) : K :=
  (1 - time) * first.coordinates.re + time * last.coordinates.re

/-- A connector along either graph preserves its original horizontal component.
The two connectors adjacent to either axis have only the displayed endpoint zero. -/
theorem connector_abscissae [CommRing K] (first last time : K) :
    connectorAbscissa (.right first) (.right last) time = 1 ∧
    connectorAbscissa (.left first) (.left last) time = -1 ∧
    connectorAbscissa (.right first) .up time = 1 - time ∧
    connectorAbscissa .up (.left last) time = -time ∧
    connectorAbscissa (.left first) .down time = time - 1 ∧
    connectorAbscissa .down (.right last) time = time := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [connectorAbscissa, coordinates] <;> ring1

/-- Each outer corner goes through the positive sector, as determined by its original determinant. -/
theorem corner_orientation [CommRing K] (lowerLeft lowerRight upperRight upperLeft : K) :
    let det (first last : TangentRay K) :=
      first.coordinates.re * last.coordinates.im - first.coordinates.im * last.coordinates.re
    det (.right lowerRight) .up = 1 ∧ det .up (.left upperRight) = 1 ∧
    det (.left upperLeft) .down = 1 ∧ det .down (.right lowerLeft) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [coordinates] <;> ring1

/-- At the upward axis, count a crossing at departure into the left chart.
The opposite departure counts negatively. The original graph arcs have a
fixed nonzero abscissa and contribute no departure at this cut. -/
private def cutCrossing : TangentRay K → TangentRay K → Int
  | .up, .left _ => 1
  | .up, .right _ => -1
  | _, _ => 0

/-- Sum the cut departures of the original connected word. -/
private def crossings (start : TangentRay K) : List (TangentRay K) → Int
  | [] => 0
  | next :: tail => cutCrossing start next + crossings next tail

/-- The upper graph word and the final two left-side connectors do not leave the upward ray. -/
private theorem crossings_left (start lower : K) (upper : List K) :
    crossings (.left start) (upper.map TangentRay.left ++ [.down, .right lower]) = 0 := by
  induction upper generalizing start with
  | nil => rfl
  | cons next remaining induction =>
    change 0 + crossings (.left next) (remaining.map TangentRay.left ++ [.down, .right lower]) = 0
    rw [induction, Int.zero_add]

/-- The lower graph and the two vertical-side joins give one positive crossing. -/
private theorem crossings_right (start lower upper : K) (following trailing : List K) :
    crossings (.right start)
      (following.map TangentRay.right ++ (.up :: .left upper ::
        (trailing.map TangentRay.left ++ [.down, .right lower]))) = 1 := by
  induction following generalizing start with
  | nil =>
    change 0 + (1 + crossings (.left upper) (trailing.map TangentRay.left ++ [.down, .right lower])) = 1
    rw [crossings_left]
    rfl
  | cons next remaining induction =>
    change 0 + crossings (.right next)
      (remaining.map TangentRay.right ++ (.up :: .left upper ::
        (trailing.map TangentRay.left ++ [.down, .right lower]))) = 1
    rw [induction, Int.zero_add]

/-- The exact exterior lift of the closed graph-strip tangent word. Each
tail lists successive slopes, including both slopes at any switch. The
original horizontal direction stays fixed along each graph, so replacing
successive graph tangents by their same-chart connectors preserves the cut
count. All slopes can live in an explicit quadratic extension. -/
def graphStripTurn (lowerStart upperStart : K) (lowerForward upperBackward : List K) : Lifted 1 :=
  let openWord := lowerForward.map TangentRay.right ++ (.up :: .left upperStart ::
    (upperBackward.map TangentRay.left ++ [.down, .right lowerStart]))
  Lifted.integerTurns (by decide +kernel) (crossings (.right lowerStart) openWord)

/-- The closed graph-strip tangent word has positive winding one. The two graph
arcs contribute no crossings and the upward side contributes one. -/
theorem graphStripTurn_eq_one (lowerStart upperStart : K) (lowerForward upperBackward : List K) :
    graphStripTurn lowerStart upperStart lowerForward upperBackward =
      Lifted.fullTurn (by decide +kernel) := by
  exact congrArg (Lifted.integerTurns (by decide +kernel))
    (crossings_right lowerStart lowerStart upperStart lowerForward upperBackward)

end TangentRay

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

end
