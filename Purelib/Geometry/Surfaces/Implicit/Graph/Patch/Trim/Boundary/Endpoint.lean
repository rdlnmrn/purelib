module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Face

/-! # Original wall occurrences for adjacent implicit trim crossings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.WallChoice

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {slopes : Slopes patch trim} {observed : Observation slopes}
variable {first : Bool}

/-- Retain the chosen original wall as a physical endpoint of the joint trim.

The same finite crossing bracket and its signed endpoints are used.
The endpoint key comes from the fixed coordinate of the original wall.
-/
public def faceEndpoint (saved : WallChoice observed first) {span : Bounds}
    (crossing : (slopes.slice first saved.upper).TransverseBracket span) : FaceEndpoint patch trim where
  clock := solvingAxis normal first
  upper := saved.upper
  fiber := edge box normal first saved.upper
  slice := slopes.slice first saved.upper
  clock_ne_normal := clockAxis_ne_normal normal (!first)
  clock_ne_trim := by
    change solvingAxis normal first ≠ clockAxis normal first
    cases first
    · exact (graphAxes_distinct normal).1
    · exact Ne.symm (graphAxes_distinct normal).1
  clock_eq := rfl
  span := span
  bracket := crossing

/-- The endpoint key keeps the original physical wall's axis and exact coordinate. -/
public theorem faceEndpoint_key (saved : WallChoice observed first) {span : Bounds}
    (crossing : (slopes.slice first saved.upper).TransverseBracket span) :
    (saved.faceEndpoint crossing).key =
      (solvingAxis normal first, box.endpoint (solvingAxis normal first) saved.upper) :=
  (rfl)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.WallChoice

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Adjacent

open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {slopes : Slopes patch trim} {observed : Observation slopes}
variable {saved : Adjacent observed} {firstSpan lastSpan : Bounds}

set_option genInjectivity false in
/-- The two original adjacent-wall brackets have checked opposite directions. -/
public structure Directed (saved : Adjacent observed)
    (first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan)
    (last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan) where
  /-- The original tangent enters on one wall and exits on the other. -/
  opposite : (saved.first.faceEndpoint first).enters ≠ (saved.last.faceEndpoint last).enters

set_option genInjectivity false in
/-- A direction check preserves both original endpoint brackets when their directions agree. -/
public inductive DirectionOutcome (saved : Adjacent observed)
    (first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan)
    (last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan) where
  /-- The original adjacent wall positions and tangent directions are admitted. -/
  | oriented (result : Directed saved first last)
  /-- Both checked wall directions point inward, or both point outward. -/
  | unresolved (same : (saved.first.faceEndpoint first).enters = (saved.last.faceEndpoint last).enters)

/-- Verify the directions with the already retained trim secant signs of both original walls. -/
public def inspectDirection (saved : Adjacent observed)
    (first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan)
    (last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan) : DirectionOutcome saved first last :=
  if same : (saved.first.faceEndpoint first).enters = (saved.last.faceEndpoint last).enters then .unresolved same
  else .oriented ⟨same⟩

namespace Directed

variable {first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan}
  {last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan}

/-- Select the actual original endpoint whose tangent points into the chart. -/
public def entry (_directed : Directed saved first last) : FaceEndpoint patch trim :=
  let before := saved.first.faceEndpoint first
  let after := saved.last.faceEndpoint last
  if before.enters then before else after

/-- Select the other actual original endpoint whose tangent leaves the chart. -/
public def exit (_directed : Directed saved first last) : FaceEndpoint patch trim :=
  let before := saved.first.faceEndpoint first
  let after := saved.last.faceEndpoint last
  if before.enters then after else before

end Directed

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Adjacent
