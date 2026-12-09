module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map

/-! Refining the actual saved outer subdivision table preserves every
original lifted source and the exact original dyadic endpoint records.
Only interval geometry is added; no cap or packet preparation is repeated. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

/-- Attaching an original source commutes with the same dyadic refinement of its retained intervals. -/
private theorem attach_refined_intervals {Source : Type u} (source : Source) (extra : Nat) :
    ∀ intervals : List Subdivision.ParameterEdge,
      (intervals.map (fun interval => (source, interval))).flatMap
          (fun label => (Subdivision.dyadicEdges extra label.2.left label.2.right).map
            (fun interval => (label.1, interval))) =
        (intervals.flatMap (fun interval =>
          Subdivision.dyadicEdges extra interval.left interval.right)).map
            (fun interval => (source, interval))
  | [] => rfl
  | interval :: remaining => by
      change (Subdivision.dyadicEdges extra interval.left interval.right).map (fun edge => (source, edge)) ++
        (remaining.map (fun edge => (source, edge))).flatMap
          (fun label => (Subdivision.dyadicEdges extra label.2.left label.2.right).map
            (fun edge => (label.1, edge))) =
        (Subdivision.dyadicEdges extra interval.left interval.right ++
          remaining.flatMap (fun edge => Subdivision.dyadicEdges extra edge.left edge.right)).map
            (fun edge => (source, edge))
      rewrite [List.Map.map_append]
      exact congrArg (List.append ((Subdivision.dyadicEdges extra interval.left interval.right).map
        (fun edge => (source, edge)))) (attach_refined_intervals source extra remaining)

/-- Refining the same ordered joined labels gives the original packet sources at the summed relative depth. -/
public theorem refined_subdivision_word (polygon : Polygon path) (extra : Nat) :
    (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).flatMap
        (fun label => (Subdivision.dyadicEdges extra label.2.left label.2.right).map
          (fun interval => (label.1, interval))) =
      cycle.sources.flatMap (fun source =>
        (Subdivision.dyadicEdges (path.sampling.depth + extra) path.first.endpoint path.last.endpoint).map
          (fun interval => (source, interval))) := by
  let expand := fun label : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
    (Subdivision.dyadicEdges extra label.2.left label.2.right).map
      (fun interval => (label.1, interval))
  let block := fun source : boundary.LiftedOccurrence identified =>
    (Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint).map
      (fun interval => (source, interval))
  calc
    _ = (cycle.sources.flatMap block).flatMap expand :=
      congrArg (fun labels => labels.flatMap expand) (subdivision_word polygon)
    _ = cycle.sources.flatMap (fun source => (block source).flatMap expand) :=
      List.Flatten.flatMap_assoc_direct block expand cycle.sources
    _ = _ := List.Flatten.flatMap_congr_direct _ _ cycle.sources (by
      intro source _member
      exact (attach_refined_intervals source extra
        (Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint)).trans
          (congrArg (List.map (fun interval => (source, interval)))
            (Subdivision.dyadicEdges_add path.sampling.depth extra path.first.endpoint path.last.endpoint).symm))

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
