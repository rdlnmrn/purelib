module

public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk
public import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Winding
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Stationary
import Purelib.Geometry.Rational.Polygon.Chain

/-! Joining the original saved base words preserves the raw winding of
the same grid walk. The inserted corner coordinates and a closed walk's
final return contribute only stationary nonvanishing polynomial edges.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Lift

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Winding.Polygon
open Purelib.Riemann.Paths.PreparedPathWinding

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

/-- The saved base-word fold preserves the ordered sum of its original unsplit grid-edge windings.

Each saved signed step supplies its original edge sum. Exact common grid
coordinates make every inserted corner edge stationary and nonvanishing;
the unchanged saved tail supplies the remaining ordered sum.
-/
private theorem read_base_winding (bank : EdgeBank frames) :
    {start middle finish : Gaussian.Basic.Canonical} → (edge : Walks.Edge grid start middle) →
    (walk : Walks.Walk grid middle finish) → (sheet : Fin degree.value) →
    (head : Head bank edge sheet) → (steps : Steps bank walk head.samples.target) →
      Basic.chainRaw polynomial head.samples.basePoint (read bank edge walk sheet head steps).baseVertices =
        ClearPath.rawWinding (Walks.Walk.cons edge walk).path
  | _, _, _, edge, .nil _, _, head, _ =>
      head.samples.base_winding.trans (Int.add_zero (ClearSegment.rawWinding edge.segment)).symm
  | _, middle, _, edge, .cons next tail, sheet, head, steps => by
      let remaining := read bank next tail head.samples.target steps.1 steps.2
      have common : Polygon.Chain.terminal head.samples.basePoint head.samples.baseVertices =
          steps.1.samples.basePoint := head.samples.base_endpoint.trans steps.1.samples.basePoint_eq.symm
      have nonzero : polynomial.eval steps.1.samples.basePoint ≠ 0 :=
        steps.1.samples.basePoint_eq.symm ▸ frames.nonzero middle next.vertices.1
      have corner := (congrArg (fun source => Basic.chainRaw polynomial source
        (steps.1.samples.basePoint :: remaining.baseVertices)) common).trans
          (Stationary.chainRaw_cons_self polynomial steps.1.samples.basePoint nonzero remaining.baseVertices)
      exact (Basic.chainRaw_append polynomial head.samples.basePoint head.samples.baseVertices
        (steps.1.samples.basePoint :: remaining.baseVertices)).trans
          (congrArg₂ (fun first last : Int => first + last) head.samples.base_winding
            (corner.trans (read_base_winding bank next tail head.samples.target steps.1 steps.2)))

variable {bank : EdgeBank frames} {start middle finish : Gaussian.Basic.Canonical}
  {edge : Walks.Edge grid start middle} {walk : Walks.Walk grid middle finish} {sheet : Fin degree.value}

/-- The complete retained base polygon has the same raw winding as its original grid walk. -/
theorem base_winding (lifted : Lift bank edge walk sheet) :
    Basic.chainRaw polynomial lifted.basePoint lifted.baseVertices =
      ClearPath.rawWinding (Walks.Walk.cons edge walk).path :=
  (congrArg (fun readings : Readings frames finish =>
    Basic.chainRaw polynomial lifted.basePoint readings.baseVertices) lifted.readings_eq).trans
      (read_base_winding bank edge walk sheet lifted.head lifted.steps)

/-- Closing the retained base samples of an original grid loop preserves that same loop's raw winding. -/
theorem closed_base_winding {walk : Walks.Walk grid middle start} (lifted : Lift bank edge walk sheet) :
    Basic.closedRaw polynomial lifted.basePoint lifted.baseVertices =
      ClearPath.rawWinding (Walks.Walk.cons edge walk).path :=
  (Stationary.closedRaw_eq_chainRaw polynomial lifted.basePoint lifted.baseVertices
    (lifted.base_endpoint.trans lifted.basePoint_eq.symm)
    (lifted.basePoint_eq.symm ▸ frames.nonzero start edge.vertices.1)).trans lifted.base_winding

end Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
