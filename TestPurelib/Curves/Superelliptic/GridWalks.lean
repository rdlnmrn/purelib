module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Inputs
import TestPurelib.Curves.Superelliptic.Meshes
import Batteries.Data.List.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Sheets.Grid
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Polynomial.Geometry.Grid.Walks.Iteration
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Residual
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.SegmentLift
import Purelib.RootIsolation.Power.Frame.SegmentLift.Homotopy
import Purelib.RootIsolation.Power.Frame.SegmentLift.Winding
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport.Lift
import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Grid.Edge.Corner
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Corner
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Endpoints
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Cycle
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Loop
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation.Power.Grid

/-! # Superelliptic gridwalks constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Riemann.Branches

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Segment
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation.RootOwnerFrames

section

open Purelib.Approximation.Gaussian

section

open Purelib.RootIsolation

/-- Degree two's actual affine grid edge transports the original cached cubic endpoint frames. -/
private def quadratic_grid_edge {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge quadratic_grid_frames.1.val.bank.grid start finish) :=
  Power.Grid.FrameBank.EdgeTransport.ofEdge quadratic_grid_frames.2 (by decide) edge

/-- Degree four reuses both original cached vertex frames throughout its finite cubic edge trace. -/
private def quartic_grid_edge {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge quartic_grid_frames.1.val.bank.grid start finish) :=
  Power.Grid.FrameBank.EdgeTransport.ofEdge quartic_grid_frames.2 (by decide) edge

/-- Degree five's other coprime residue uses the same finite transport between cached grid frames. -/
private def quintic_grid_edge {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge quintic_grid_frames.1.val.bank.grid start finish) :=
  Power.Grid.FrameBank.EdgeTransport.ofEdge quintic_grid_frames.2 (by decide) edge

/-- The original quartic double cover constructs the shared finite transport between its cached endpoint frames. -/
private def quartic_double_grid_edge {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge quartic_double_grid_frames.1.val.bank.grid start finish) :=
  Power.Grid.FrameBank.EdgeTransport.ofEdge quartic_double_grid_frames.2 (by decide) edge

/-- Degree two materializes each original positive cubic grid-edge transport once. -/
private def quadratic_grid_edges := Power.Grid.EdgeBank.ofFrames quadratic_grid_frames.2 (by decide)

/-- Degree four retains the complete positive edge bank of its same original cubic vertex frames. -/
private def quartic_grid_edges := Power.Grid.EdgeBank.ofFrames quartic_grid_frames.2 (by decide)

/-- Degree five's other coprime residue uses the shared complete positive edge-bank producer. -/
private def quintic_grid_edges := Power.Grid.EdgeBank.ofFrames quintic_grid_frames.2 (by decide)

/-- The original quartic double cover materializes the same checked grid-edge bank at sheet count two. -/
private def quartic_double_grid_edges := Power.Grid.EdgeBank.ofFrames quartic_double_grid_frames.2 (by decide)

/-- Sample a retained quintic cubic edge without rebuilding its cached transport or original endpoint frames. -/
private def quintic_cached_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3) := entry.transport.lift sheet

/-- The original quartic double cover samples the same retained finite trace at sheet count two. -/
private def quartic_double_cached_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2) := entry.transport.lift sheet

/-- Every quintic cubic sample keeps the synchronized parameters and actual original cached endpoint label. -/
private theorem quintic_cached_grid_lift_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    lifted.samples.vertices.length = lifted.samples.parameters.length ∧
      lifted.target = entry.matching.forward sheet := by
  refine ⟨lifted.samples.synchronized, ?_⟩
  exact lifted.target_eq.trans (congrArg (fun matching => matching.forward sheet) entry.matching_eq.symm)

/-- The original double cover retains the same sampled path positions and stored endpoint bijection. -/
private theorem quartic_double_cached_grid_lift_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    lifted.samples.vertices.length = lifted.samples.parameters.length ∧
      lifted.target = entry.matching.forward sheet := by
  refine ⟨lifted.samples.synchronized, ?_⟩
  exact lifted.target_eq.trans (congrArg (fun matching => matching.forward sheet) entry.matching_eq.symm)

/-- The sampled quintic cubic finish consumes its original retained root-program comparison at the cached label. -/
private def quintic_cached_grid_lift_equivalent {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :=
  Budget.Transport.Lift.terminal_equivalent entry.transport.transport lifted

/-- The original double cover reuses that same terminal comparison without following its trace again. -/
private def quartic_double_cached_grid_lift_equivalent {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :=
  Budget.Transport.Lift.terminal_equivalent entry.transport.transport lifted

/-- The actual retained quintic cubic samples construct their finite coordinate-phase telescope internally. -/
private def quintic_cached_grid_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :=
  Power.Frame.Preparation.Segment.Budget.Trace.Lift.phase entry.transport.budget lifted.samples

/-- The original double cover uses the same internally constructed phase telescope on its actual cached path. -/
private def quartic_double_cached_grid_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :=
  Power.Frame.Preparation.Segment.Budget.Trace.Lift.phase entry.transport.budget lifted.samples

/-- Every point of every retained quintic cubic root edge has the same constructed positive quadrance floor. -/
private theorem quintic_cached_grid_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges lifted.samples.base lifted.samples.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  lifted.samples.edge_normSq_lower edge member inside

/-- The original double cover retains a positive bound along the same complete rational sample segments. -/
private theorem quartic_double_cached_grid_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges lifted.samples.base lifted.samples.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  lifted.samples.edge_normSq_lower edge member inside

section

/-- Every retained quintic cubic root edge is compared with its same original parameter interval's radicand chord. -/
private theorem quintic_cached_grid_power_residual {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    List.Forall₂ (Budget.Trace.PowerResidual entry.transport.budget)
      (Rational.Polygon.Chain.edges lifted.samples.base lifted.samples.vertices)
      (Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) := lifted.samples.power_residual

/-- The original double cover retains the same complete ordered comparison without extra residual witnesses. -/
private theorem quartic_double_cached_grid_power_residual {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    List.Forall₂ (Budget.Trace.PowerResidual entry.transport.budget)
      (Rational.Polygon.Chain.edges lifted.samples.base lifted.samples.vertices)
      (Budget.Trace.parameterEdges
      (segment := entry.edge.segment)
      entry.transport.transport.trace) := lifted.samples.power_residual

/-- The actual quintic cubic edge budget internally pays its whole-chord residual comparison. -/
private theorem quintic_cached_grid_residual_payment {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (entry : Power.Grid.EdgeBank.Entry frames) :
    4096 * entry.transport.budget.residualBound ≤ margin entry.edge.segment / 64 :=
  entry.transport.budget.residualBound_small

/-- The retained double-cover edge pays the same quantitative comparison using its original cached radius. -/
private theorem quartic_double_cached_grid_residual_payment {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (entry : Power.Grid.EdgeBank.Entry frames) :
    4096 * entry.transport.budget.residualBound ≤ margin entry.edge.segment / 64 :=
  entry.transport.budget.residualBound_small

open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon.Comparison (ChainHomotopyFormula SegmentHomotopyFormula)

/-- The actual quintic cubic root path compares with the original polynomial throughout every retained base edge. -/
private theorem quintic_cached_grid_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 2) quinticCurve.polynomial
      lifted.samples.base lifted.samples.vertices (entry.edge.segment.pointAt Budget.startParameter.parameter)
      (lifted.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter) :=
  lifted.samples.homotopy

/-- The original double cover constructs the same actual polynomial comparison without a supplied homotopy. -/
private theorem quartic_double_cached_grid_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2)
    (lifted : Budget.Transport.Lift entry.transport.transport sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 1) quarticDoubleCurve.polynomial
      lifted.samples.base lifted.samples.vertices (entry.edge.segment.pointAt Budget.startParameter.parameter)
      (lifted.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter) :=
  lifted.samples.homotopy

/-- The quintic cubic constructs its actual retained corner comparison and whole-chord clearance internally. -/
private theorem quintic_cached_grid_corner {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical}
    {firstEdge : Geometry.Grid.Walks.Edge grid start middle}
    {lastEdge : Geometry.Grid.Walks.Edge grid middle finish}
    (first : Power.Grid.FrameBank.EdgeTransport frames firstEdge)
    (last : Power.Grid.FrameBank.EdgeTransport frames lastEdge) (sheet : Fin 3)
    (incoming : Budget.Transport.Lift first.transport sheet)
    (outgoing : Budget.Transport.Lift last.transport incoming.target) :
    SegmentHomotopyFormula (Coordinate.coordinatePositivePower 2) quinticCurve.polynomial
      (Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices)
      outgoing.samples.base middle middle ∧
      0 < min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ∧
        ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
          min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ≤
            Gaussian.Norm.Basic.normSq
              (Rational.Affine.line
                (Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices)
                (outgoing.samples.base -
                  Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices) time) := by
  refine ⟨first.sample_corner_homotopy last incoming outgoing, ?_, ?_⟩
  · exact Fraction.Order.Basic.lt_min
      first.budget.rootQuadranceFloor_positive last.budget.rootQuadranceFloor_positive
  · intro time inside
    exact first.sample_corner_normSq_lower last incoming outgoing inside

/-- The original double cover constructs its actual retained corner comparison and whole-chord clearance internally. -/
private theorem quartic_double_cached_grid_corner {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical}
    {firstEdge : Geometry.Grid.Walks.Edge grid start middle}
    {lastEdge : Geometry.Grid.Walks.Edge grid middle finish}
    (first : Power.Grid.FrameBank.EdgeTransport frames firstEdge)
    (last : Power.Grid.FrameBank.EdgeTransport frames lastEdge) (sheet : Fin 2)
    (incoming : Budget.Transport.Lift first.transport sheet)
    (outgoing : Budget.Transport.Lift last.transport incoming.target) :
    SegmentHomotopyFormula (Coordinate.coordinatePositivePower 1) quarticDoubleCurve.polynomial
      (Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices)
      outgoing.samples.base middle middle ∧
      0 < min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ∧
        ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
          min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ≤
            Gaussian.Norm.Basic.normSq
              (Rational.Affine.line
                (Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices)
                (outgoing.samples.base -
                  Rational.Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices) time) := by
  refine ⟨first.sample_corner_homotopy last incoming outgoing, ?_, ?_⟩
  · exact Fraction.Order.Basic.lt_min
      first.budget.rootQuadranceFloor_positive last.budget.rootQuadranceFloor_positive
  · intro time inside
    exact first.sample_corner_normSq_lower last incoming outgoing inside

open Purelib.RootIsolation.Power.Grid.EdgeBank (Connection)

/-- The quintic cubic samples either orientation using the same retained edge and original endpoint maps. -/
private def quintic_cached_signed_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3) :=
  Connection.Lift.ofConnection connection sheet

/-- The quintic cubic samples a reverse edge through its original cached inverse without rebuilding its transport. -/
private def quintic_cached_reverse_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 3) :=
  Connection.Lift.ofConnection (.backward entry rfl) sheet

/-- The quintic cubic's signed readings retain both requested base endpoints and the original cached endpoint action. -/
private theorem quintic_cached_signed_grid_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3)
    (lifted : Connection.Lift connection sheet) :
    lifted.target = connection.matching.forward sheet ∧ lifted.basePoint = start ∧
      Rational.Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish ∧
        lifted.vertices.length = lifted.baseVertices.length :=
  ⟨lifted.target_eq, lifted.basePoint_eq, lifted.base_endpoint, lifted.synchronized⟩

/-- The quintic cubic constructs its signed whole-word polynomial comparison without another homotopy witness. -/
private theorem quintic_cached_signed_grid_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3)
    (lifted : Connection.Lift connection sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 2) quinticCurve.polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices := lifted.homotopy

/-- The quintic cubic constructs its phase on the actual retained signed root polygon. -/
private def quintic_cached_signed_grid_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3)
    (lifted : Connection.Lift connection sheet) := Connection.Lift.phase connection lifted

/-- The quintic cubic's signed root edges retain their same positive budget throughout each actual affine chord. -/
private theorem quintic_cached_signed_grid_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3)
    (lifted : Connection.Lift connection sheet) (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    connection.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  lifted.edge_normSq_lower edge member inside

/-- The original quartic double cover samples either orientation using the same retained edge and original endpoint
maps. -/
private def quartic_double_cached_signed_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2) :=
  Connection.Lift.ofConnection connection sheet

/-- The original quartic double cover samples a reverse edge through its original cached inverse without rebuilding
its transport. -/
private def quartic_double_cached_reverse_grid_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    (entry : Power.Grid.EdgeBank.Entry frames) (sheet : Fin 2) :=
  Connection.Lift.ofConnection (.backward entry rfl) sheet

/-- The original quartic double cover's signed readings retain both requested base endpoints and the original
cached endpoint action. -/
private theorem quartic_double_cached_signed_grid_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2)
    (lifted : Connection.Lift connection sheet) :
    lifted.target = connection.matching.forward sheet ∧ lifted.basePoint = start ∧
      Rational.Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish ∧
        lifted.vertices.length = lifted.baseVertices.length :=
  ⟨lifted.target_eq, lifted.basePoint_eq, lifted.base_endpoint, lifted.synchronized⟩

/-- The original quartic double cover constructs its signed whole-word polynomial comparison without another
homotopy witness. -/
private theorem quartic_double_cached_signed_grid_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2)
    (lifted : Connection.Lift connection sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 1) quarticDoubleCurve.polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices := lifted.homotopy

/-- The original quartic double cover constructs its phase on the actual retained signed root polygon. -/
private def quartic_double_cached_signed_grid_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2)
    (lifted : Connection.Lift connection sheet) := Connection.Lift.phase connection lifted

/-- The original quartic double cover's signed root edges retain their same positive budget throughout each actual
affine chord. -/
private theorem quartic_double_cached_signed_grid_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2)
    (lifted : Connection.Lift connection sheet) (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    connection.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  lifted.edge_normSq_lower edge member inside

/-- Both actual signed endpoint programs retain their original cached grid-frame comparisons. -/
private def quintic_signed_grid_endpoints {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 3)
    (lifted : Connection.Lift connection sheet) :=
  (Connection.Lift.source_equivalent connection lifted, Connection.Lift.terminal_equivalent connection lifted)

/-- The same signed corner compares its two actual endpoint root programs without another classification. -/
private def quintic_signed_grid_corner {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 3)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :=
  Connection.Lift.corner_equivalent first last incoming outgoing

/-- Concatenating the actual signed root words constructs the polynomial comparison across their original corner. -/
private theorem quintic_signed_grid_append_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 3)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 2) quinticCurve.polynomial
      incoming.base (incoming.vertices ++ outgoing.base :: outgoing.vertices)
      incoming.basePoint (incoming.baseVertices ++ outgoing.basePoint :: outgoing.baseVertices) :=
  Connection.Lift.append_homotopy first last incoming outgoing

/-- The same original signed root words and their connector construct their finite phase telescope internally. -/
private def quintic_signed_grid_append_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 3)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :=
  Connection.Lift.append_phase first last incoming outgoing

/-- Every point of the actual signed concatenation retains the positive minimum of its original numerical budgets. -/
private theorem quintic_signed_grid_append_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 3)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges incoming.base
      (incoming.vertices ++ outgoing.base :: outgoing.vertices))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ∧
      min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ≤
        Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  ⟨Fraction.Order.Basic.lt_min first.entry.transport.budget.rootQuadranceFloor_positive
    last.entry.transport.budget.rootQuadranceFloor_positive,
    Connection.Lift.append_edge_normSq_lower first last incoming outgoing edge member inside⟩

/-- Both actual signed endpoint programs retain their original cached grid-frame comparisons. -/
private def quartic_double_signed_grid_endpoints {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish) (sheet : Fin 2)
    (lifted : Connection.Lift connection sheet) :=
  (Connection.Lift.source_equivalent connection lifted, Connection.Lift.terminal_equivalent connection lifted)

/-- The same signed corner compares its two actual endpoint root programs without another classification. -/
private def quartic_double_signed_grid_corner {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 2)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :=
  Connection.Lift.corner_equivalent first last incoming outgoing

/-- Concatenating the actual signed root words constructs the polynomial comparison across their original corner. -/
private theorem quartic_double_signed_grid_append_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 2)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 1) quarticDoubleCurve.polynomial
      incoming.base (incoming.vertices ++ outgoing.base :: outgoing.vertices)
      incoming.basePoint (incoming.baseVertices ++ outgoing.basePoint :: outgoing.baseVertices) :=
  Connection.Lift.append_homotopy first last incoming outgoing

/-- The same original signed root words and their connector construct their finite phase telescope internally. -/
private def quartic_double_signed_grid_append_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 2)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target) :=
  Connection.Lift.append_phase first last incoming outgoing

/-- Every point of the actual signed concatenation retains the positive minimum of its original numerical budgets. -/
private theorem quartic_double_signed_grid_append_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical}
    (first : Connection frames start middle) (last : Connection frames middle finish) (sheet : Fin 2)
    (incoming : Connection.Lift first sheet) (outgoing : Connection.Lift last incoming.target)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Rational.Polygon.Chain.edges incoming.base
      (incoming.vertices ++ outgoing.base :: outgoing.vertices))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ∧
      min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ≤
        Gaussian.Norm.Basic.normSq (Rational.Affine.line edge.1 (edge.2 - edge.1) time) :=
  ⟨Fraction.Order.Basic.lt_min first.entry.transport.budget.rootQuadranceFloor_positive
    last.entry.transport.budget.rootQuadranceFloor_positive,
    Connection.Lift.append_edge_normSq_lower first last incoming outgoing edge member inside⟩

/-- The original nonempty grid walk samples every signed edge once and retains its same joined readings. -/
private def quintic_grid_walk_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 3) := EdgeBank.Lift.ofWalk bank edge walk sheet

/-- The complete saved grid walk retains the original endpoint action and both original base vertices. -/
private theorem quintic_grid_walk_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) :
    lifted.target = (bank.along (.cons edge walk)).forward sheet ∧ lifted.basePoint = start ∧
      Rational.Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish ∧
        Rational.Polygon.Chain.terminal lifted.base lifted.vertices = lifted.terminal.point :=
  ⟨lifted.target_eq, lifted.basePoint_eq, lifted.base_endpoint, lifted.endpoint⟩

/-- The complete original signed grid-word caches construct their same synchronized polynomial comparison. -/
private theorem quintic_grid_walk_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 2) quinticCurve.polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices := lifted.homotopy

/-- The complete original signed grid word constructs its finite phase using the same cached numerical floor. -/
private def quintic_grid_walk_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) := lifted.phase

/-- Every actual edge and retained corner of the complete saved word has the same positive cached coordinate bound. -/
private theorem quintic_grid_walk_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet)
    (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : rootEdge ∈ Rational.Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < lifted.floor ∧ lifted.floor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time) :=
  ⟨lifted.floor_positive, lifted.edge_normSq_lower rootEdge member inside⟩

/-- A returned original sheet compares the saved last root program with the same actual starting root program. -/
private def quintic_grid_walk_closing_equivalent {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :=
  lifted.closing_equivalent returned

/-- The same returned grid-loop packet constructs its complete closed phase without another root preparation. -/
private def quintic_grid_walk_closed_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :=
  lifted.closed_phase returned

/-- The same actual returned root and base polygons retain equal closed integer winding. -/
private theorem quintic_grid_walk_closed_raw {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 3) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    Winding.Polygon.Basic.closedRaw quinticCurve.polynomial lifted.basePoint lifted.baseVertices =
      Winding.Polygon.Basic.closedRaw (Coordinate.coordinatePositivePower 2)
        lifted.base lifted.vertices := lifted.closed_raw returned

/-- The original nonempty grid walk samples every signed edge once and retains its same joined readings. -/
private def quartic_double_grid_walk_lift {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 2) := EdgeBank.Lift.ofWalk bank edge walk sheet

/-- The complete saved grid walk retains the original endpoint action and both original base vertices. -/
private theorem quartic_double_grid_walk_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) :
    lifted.target = (bank.along (.cons edge walk)).forward sheet ∧ lifted.basePoint = start ∧
      Rational.Polygon.Chain.terminal lifted.basePoint lifted.baseVertices = finish ∧
        Rational.Polygon.Chain.terminal lifted.base lifted.vertices = lifted.terminal.point :=
  ⟨lifted.target_eq, lifted.basePoint_eq, lifted.base_endpoint, lifted.endpoint⟩

/-- The complete original signed grid-word caches construct their same synchronized polynomial comparison. -/
private theorem quartic_double_grid_walk_homotopy {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) :
    ChainHomotopyFormula (Coordinate.coordinatePositivePower 1) quarticDoubleCurve.polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices := lifted.homotopy

/-- The complete original signed grid word constructs its finite phase using the same cached numerical floor. -/
private def quartic_double_grid_walk_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) := lifted.phase

/-- Every actual edge and retained corner of the complete saved word has the same positive cached coordinate bound. -/
private theorem quartic_double_grid_walk_clearance {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle finish : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle finish)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet)
    (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : rootEdge ∈ Rational.Polygon.Chain.edges lifted.base lifted.vertices)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < lifted.floor ∧ lifted.floor ≤
      Gaussian.Norm.Basic.normSq (Rational.Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time) :=
  ⟨lifted.floor_positive, lifted.edge_normSq_lower rootEdge member inside⟩

/-- A returned original sheet compares the saved last root program with the same actual starting root program. -/
private def quartic_double_grid_walk_closing_equivalent {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :=
  lifted.closing_equivalent returned

/-- The same returned grid-loop packet constructs its complete closed phase without another root preparation. -/
private def quartic_double_grid_walk_closed_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :=
  lifted.closed_phase returned

/-- The same actual returned root and base polygons retain equal closed integer winding. -/
private theorem quartic_double_grid_walk_closed_raw {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩}
    {start middle : Gaussian.Basic.Canonical} (bank : Power.Grid.EdgeBank frames)
    (edge : Geometry.Grid.Walks.Edge grid start middle) (walk : Geometry.Grid.Walks.Walk grid middle start)
    (sheet : Fin 2) (lifted : EdgeBank.Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    Winding.Polygon.Basic.closedRaw quarticDoubleCurve.polynomial lifted.basePoint lifted.baseVertices =
      Winding.Polygon.Basic.closedRaw (Coordinate.coordinatePositivePower 1)
        lifted.base lifted.vertices := lifted.closed_raw returned

/-- The original cell boundary constructs and samples its first sheet return without an extra certificate. -/
private def quintic_grid_boundary_cycle {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quinticCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 3) :=
  bank.boundaryCycle cell member sheet

/-- The saved first-return cycle has a bounded positive period and closes its actual numerical samples. -/
private theorem quintic_grid_boundary_cycle_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quinticCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 3)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :
    0 < cycle.period ∧ cycle.period ≤ 3 ∧ cycle.samples.target = sheet :=
  ⟨cycle.period_positive, cycle.period_le, cycle.returns⟩

/-- Every positive shorter traversal of the same actual cell boundary misses the original starting sheet. -/
private theorem quintic_grid_boundary_cycle_first {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quinticCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 3)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet)
    (copies : Nat) (positive : 0 < copies) (small : copies < cycle.period) :
    (bank.along ((CellBoundary.Cell.boundaryWalk cell member).repeat copies)).forward sheet ≠
      sheet :=
  cycle.no_early_return copies positive small

/-- The automatic first-return packet constructs its closed phase from the same saved numerical words. -/
private def quintic_grid_boundary_cycle_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quinticCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 3)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :=
  cycle.closed_phase

/-- The automatic first-return packet identifies its actual polynomial and powered-root closed winding. -/
private theorem quintic_grid_boundary_cycle_raw {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quinticCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 3)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :
    Winding.Polygon.Basic.closedRaw quinticCurve.polynomial cycle.samples.basePoint cycle.samples.baseVertices =
      Winding.Polygon.Basic.closedRaw (Coordinate.coordinatePositivePower 2)
        cycle.samples.base cycle.samples.vertices := cycle.closed_raw

/-- The original cell boundary constructs and samples its first sheet return without an extra certificate. -/
private def quartic_double_grid_boundary_cycle {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quarticDoubleCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 2) :=
  bank.boundaryCycle cell member sheet

/-- The saved first-return cycle has a bounded positive period and closes its actual numerical samples. -/
private theorem quartic_double_grid_boundary_cycle_readback {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quarticDoubleCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 2)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :
    0 < cycle.period ∧ cycle.period ≤ 2 ∧ cycle.samples.target = sheet :=
  ⟨cycle.period_positive, cycle.period_le, cycle.returns⟩

/-- Every positive shorter traversal of the same actual cell boundary misses the original starting sheet. -/
private theorem quartic_double_grid_boundary_cycle_first {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quarticDoubleCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 2)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet)
    (copies : Nat) (positive : 0 < copies) (small : copies < cycle.period) :
    (bank.along ((CellBoundary.Cell.boundaryWalk cell member).repeat copies)).forward sheet ≠
      sheet :=
  cycle.no_early_return copies positive small

/-- The automatic first-return packet constructs its closed phase from the same saved numerical words. -/
private def quartic_double_grid_boundary_cycle_phase {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quarticDoubleCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 2)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :=
  cycle.closed_phase

/-- The automatic first-return packet identifies its actual polynomial and powered-root closed winding. -/
private theorem quartic_double_grid_boundary_cycle_raw {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    {frames : Power.Grid.FrameBank grid ⟨2, by decide⟩} (bank : Power.Grid.EdgeBank frames)
    (cell : Geometry.Grid.ClearGrid.Cell quarticDoubleCurve.polynomial ambient) (member : cell ∈ grid.cells)
    (sheet : Fin 2)
    (cycle : EdgeBank.Lift.Cycle bank (CellBoundary.Cell.boundaryWalk cell member) sheet) :
    Winding.Polygon.Basic.closedRaw quarticDoubleCurve.polynomial cycle.samples.basePoint cycle.samples.baseVertices =
      Winding.Polygon.Basic.closedRaw (Coordinate.coordinatePositivePower 1)
        cycle.samples.base cycle.samples.vertices := cycle.closed_raw

end

/-- The quintic cubic reads a geometric refinement from the same retained automatic grid-edge bank. -/
private def quintic_cached_grid_edge_refinement
    (ambient : Rational.Box) {grid : Geometry.Grid.ClearGrid quinticCurve.polynomial ambient}
    (frames : Power.Grid.FrameBank grid quinticCurve.toCurve.rootDegree)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge grid start finish) (extra : Nat) :=
  cached_grid_edge_refinement frames (by decide) bank same edge extra

/-- The original quartic double cover refines its stored edge word without rebuilding its bank or transport. -/
private def quartic_double_cached_grid_edge_refinement
    (ambient : Rational.Box) {grid : Geometry.Grid.ClearGrid quarticDoubleCurve.polynomial ambient}
    (frames : Power.Grid.FrameBank grid ⟨2, by decide⟩)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    {start finish : Gaussian.Basic.Canonical}
    (edge : Geometry.Grid.Walks.Edge grid start finish) (extra : Nat) :=
  cached_grid_edge_refinement frames (by decide) bank same edge extra

/-- Degree two reads actual cubic sheet values from its same original cached lifted vertex owners. -/
private def quadratic_grid_values (vertices : Power.Grid.VertexBank quadratic_grid_frames.1.val.bank.grid)
    (index : Fin (vertices.liftedCount quadraticCurve.toCurve.rootDegree)) :=
  quadraticCurve.toCurve.gridSheetValue rfl quadratic_grid_frames.2 vertices index

/-- Degree four retains the original indexed root program as its actual curve sheet coordinate. -/
private def quartic_grid_values (vertices : Power.Grid.VertexBank quartic_grid_frames.1.val.bank.grid)
    (index : Fin (vertices.liftedCount quarticCurve.toCurve.rootDegree)) :=
  quarticCurve.toCurve.gridSheetValue rfl quartic_grid_frames.2 vertices index

/-- Degree five's other coprime residue uses the same retained-vertex curve sheet constructor. -/
private def quintic_grid_values (vertices : Power.Grid.VertexBank quintic_grid_frames.1.val.bank.grid)
    (index : Fin (vertices.liftedCount quinticCurve.toCurve.rootDegree)) :=
  quinticCurve.toCurve.gridSheetValue rfl quintic_grid_frames.2 vertices index

/-- The original quartic double cover keeps its nominal curve and original two-root vertex occurrences. -/
private def quartic_double_grid_values (vertices : Power.Grid.VertexBank quartic_double_grid_frames.1.val.bank.grid)
    (index : Fin (vertices.liftedCount ⟨2, by decide⟩)) :=
  quarticDoubleCurve.gridSheetValue (degree := ⟨2, by decide⟩) rfl quartic_double_grid_frames.2 vertices index

/-- Genus zero constructs the same actual sheet view on any retained clear grid of its original polynomial. -/
private def linear_grid_values {ambient : Rational.Box} {grid : Geometry.Grid.ClearGrid linearCurve.polynomial ambient}
    (frames : Power.Grid.FrameBank grid linearCurve.toCurve.rootDegree) (vertices : Power.Grid.VertexBank grid)
    (index : Fin (vertices.liftedCount linearCurve.toCurve.rootDegree)) :=
  linearCurve.toCurve.gridSheetValue rfl frames vertices index

/-- Positive-count lifted indices retain both original bounded coordinates and keep distinct sheet labels separate. -/
private theorem grid_lifted_indices
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} (vertices : Power.Grid.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex grid point) (sheet : Fin degree.value) :
    vertices.liftedCoordinate degree (vertices.liftedIndex degree point member sheet) = point ∧
      vertices.liftedSheet degree (vertices.liftedIndex degree point member sheet) = sheet :=
  ⟨vertices.liftedCoordinate_index degree point member sheet, vertices.liftedSheet_index degree point member sheet⟩

/-- A shared three-sheet product index retains the last label of its third original base row. -/
private theorem three_sheet_product_index :
    (Fin.Product.Code.encode (⟨2, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 3)).val = 8 ∧
      Fin.Product.Code.first (by decide) (⟨8, by decide⟩ : Fin (3 * 4)) = (⟨2, by decide⟩ : Fin 4) ∧
        Fin.Product.Code.second (by decide) (⟨8, by decide⟩ : Fin (3 * 4)) = (⟨2, by decide⟩ : Fin 3) := by decide

/-- Reversing a retained grid edge reverses its actual indexed lift on the same transported original sheet. -/
private theorem grid_indexed_edge_reverse
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    (bank : Power.Grid.EdgeBank frames) (vertices : Power.Grid.VertexBank grid)
    (edge : Geometry.Grid.Walks.Edge grid start finish) (sheet : Fin degree.value) :
    bank.indexedEdge vertices (.reverse edge) ((bank.edge edge).matching.forward sheet) =
      (bank.indexedEdge vertices edge sheet).reverse := bank.indexedEdge_reverse vertices edge sheet

/-- Cached queries retain the same original edge entry in reverse and the exact original endpoint coordinates. -/
private theorem grid_edge_bank_queries
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    (bank : Power.Grid.EdgeBank frames) (edge : Geometry.Grid.Walks.Edge grid start finish) (index : Fin degree.value) :
    (bank.edge edge).pointAt 0 = start ∧ (bank.edge edge).pointAt 1 = finish ∧
      (bank.edge (.reverse edge)).entry = (bank.edge edge).entry ∧
        (bank.edge (.reverse edge)).matching.forward index = (bank.edge edge).matching.backward index := by
  refine ⟨(bank.edge edge).pointAt_zero, (bank.edge edge).pointAt_one, ?_, bank.edge_reverse_forward edge index⟩
  change (bank.edge edge).reverse.entry = (bank.edge edge).entry
  cases bank.edge edge <;> rfl

/-- Both cached traversal directions stay in the original grid ambient and retain certified nonzero radicands. -/
private theorem grid_edge_bank_geometry
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    (bank : Power.Grid.EdgeBank frames) (edge : Geometry.Grid.Walks.Edge grid start finish)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    ambient.Contains ((bank.edge edge).pointAt parameter) ∧
      polynomial.eval ((bank.edge edge).pointAt parameter) ≠ 0 ∧
        ambient.Contains ((bank.edge (.reverse edge)).pointAt parameter) ∧
          polynomial.eval ((bank.edge (.reverse edge)).pointAt parameter) ≠ 0 :=
  ⟨(bank.edge edge).pointAt_contains parameter inside, (bank.edge edge).pointAt_eval_ne_zero parameter inside,
    (bank.edge (.reverse edge)).pointAt_contains parameter inside,
      (bank.edge (.reverse edge)).pointAt_eval_ne_zero parameter inside⟩

/-- A cached edge query reads a retained actual terminal-root comparison from its original transport rows. -/
private def grid_edge_bank_program_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    (bank : Power.Grid.EdgeBank frames) (edge : Geometry.Grid.Walks.Edge grid start finish) (index : Fin degree.value)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  ((bank.edge edge).entry.transport.transport.terminal_equivalent index).compare leftStart rightStart target positive

/-- A completed grid-edge trace retains both original endpoint frames and both inverse laws on their sheet indices. -/
private theorem grid_edge_ownership
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    {edge : Geometry.Grid.Walks.Edge grid start finish}
    (value : Power.Grid.FrameBank.EdgeTransport frames edge) (index : Fin degree.value) :
    value.transport.source.original = frames.initialFrame edge ∧
      value.transport.terminal.original = frames.finalFrame edge ∧
        value.matching.backward (value.matching.forward index) = index ∧
          value.matching.forward (value.matching.backward index) = index :=
  ⟨value.transport.source_original, value.transport.terminal_original,
    value.matching.backward_forward index, value.matching.forward_backward index⟩

/-- An edge's terminal root compares with its actual selected original cached endpoint occurrence. -/
private def grid_edge_endpoint_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    {start finish : Gaussian.Basic.Canonical} {frames : Power.Grid.FrameBank grid degree}
    {edge : Geometry.Grid.Walks.Edge grid start finish}
    (value : Power.Grid.FrameBank.EdgeTransport frames edge) (index : Fin degree.value)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (value.transport.terminal_equivalent index).compare leftStart rightStart target positive

/-- The original two-owner frame interface uses the same complete finite frame-comparison constructor. -/
private def square_owner_frame_comparison {parameter : Gaussian.Basic.Canonical}
    (first last : Purelib.Riemann.RootContinuation.RootOwnerFrames.OwnerFrame parameter) :=
  Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame.Comparison.ofFrames first last

/-- Every queried original grid vertex retains nonzero radicand evidence and its same original power-root indices. -/
private theorem grid_power_frame_ownership
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    (frames : Purelib.RootIsolation.Power.Grid.FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex grid point) (index : Fin degree.value) :
    polynomial.eval point ≠ 0 ∧
      ((frames.rootFrame point member).select ((frames.rootFrame point member).owners index)).index = index :=
  ⟨frames.nonzero point member, Purelib.RootIsolation.Power.Grid.FrameBank.select_self frames point member index⟩

/-- A vertex query compares to the same cached original occurrence without reconstructing its fibre frame. -/
private def grid_power_frame_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    (frames : Purelib.RootIsolation.Power.Grid.FrameBank grid degree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex grid point)
    (occurrence : Purelib.RootIsolation.Power.Occurrence (polynomial.eval point) degree)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (frames.compare point member occurrence).compare leftStart rightStart target positive

end

end

end TestPurelib.Curves.Superelliptic.Inputs
