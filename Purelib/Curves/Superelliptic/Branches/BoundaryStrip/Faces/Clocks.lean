module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed.Endpoints
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The ordered gaps of a retained outer-subdivision row -/

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin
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
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested}

namespace OuterSubdivision

set_option cleanup.letToHave false in
/-- The actual reversed child clocks of one retained row have gaps summing to one.

The two endpoint laws fix the original unit interval. The matching
clocks of each pair of adjacent children enter the finite sum twice
with opposite signs, preserving the row's stored reversed order.
-/
public theorem reversed_gaps_sum
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (width_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (row : Fin count) :
    let entry (fan : Fin (interior + 1)) :=
      entryAtCode polygon count count_eq (interior + 1) width_eq indexed indexed_eq (Code.encode row fan.rev)
    sumFin (fun fan : Fin (interior + 1) => (entry fan).right - (entry fan).left) = 1 := by
  intro entry
  let clock (vertex : Fin ((interior + 1) + 1)) : Fraction.Rational :=
    if h : vertex.val < interior + 1 then (entry ⟨vertex.val, h⟩).right else 0
  have indexRead (fan : Fin (interior + 1)) :
      (entry fan).parent.index.val = row.val ∧ (entry fan).index.val = fan.rev.val :=
    entryAtCode_indices polygon count count_eq (interior + 1) width_eq indexed indexed_eq row fan.rev
  have right (fan : Fin (interior + 1)) : clock fan.castSucc = (entry fan).right :=
    dite_eq_left fan.isLt
  have left (fan : Fin (interior + 1)) : clock fan.succ = (entry fan).left := by
    by_cases follows : fan.val + 1 < interior + 1
    · let next : Fin (interior + 1) := ⟨fan.val + 1, follows⟩
      have first := indexRead fan
      have last := indexRead next
      have sameRow : (entry next).parent.index = (entry fan).parent.index :=
        Fin.ext (last.1.trans first.1.symm)
      have reversed : next.rev.val + 1 = fan.rev.val := by
        change interior + 1 - (fan.val + 1 + 1) + 1 = interior + 1 - (fan.val + 1)
        omega0
      have adjacent : (entry next).index.val + 1 = (entry fan).index.val :=
        ((congrArg (· + 1) last.2).trans reversed).trans first.2.symm
      exact (dite_eq_left follows).trans ((entry next).right_eq_left_of_adjacent (entry fan) sameRow adjacent)
    · have finalRev : fan.rev.val = 0 := by
        change interior + 1 - (fan.val + 1) = 0
        have bound := fan.isLt
        omega0
      exact (dite_eq_right follows).trans ((entry fan).left_zero ((indexRead fan).2.trans finalRev)).symm
  have firstRev : (0 : Fin (interior + 1)).rev.val + 1 = interior + 1 := by
    change interior + 1 - (0 + 1) + 1 = interior + 1
    omega0
  let parent := (entry 0).parent
  have parentCount : parent.count = interior + 1 :=
    parent.count_eq.trans ((congrArg List.length parent.children_eq).trans
      ((Subdivision.dyadicEdges_length _ parent.original.2.left parent.original.2.right).trans width_eq.symm))
  have firstChild : (entry 0).index.val + 1 = parent.count :=
    ((congrArg (· + 1) (indexRead 0).2).trans firstRev).trans parentCount.symm
  have firstClock : clock 0 = 1 :=
    (dite_eq_left (Nat.zero_lt_succ interior)).trans ((entry 0).right_one firstChild)
  have lastClock : clock (Fin.last (interior + 1)) = 0 := dite_eq_right (Nat.lt_irrefl _)
  let ascending (vertex : Fin ((interior + 1) + 1)) := -(clock vertex)
  calc
    _ = sumFin (fun fan : Fin (interior + 1) => ascending fan.succ - ascending fan.castSucc) := by
      apply sumFin_congr
      intro fan
      dsimp only [ascending]
      rewrite [right fan, left fan]
      ring1
    _ = ascending (Fin.last (interior + 1)) - ascending 0 := sumFin_successive_differences ascending
    _ = 1 := by
      dsimp only [ascending]
      rewrite [lastClock, firstClock]
      decide

end OuterSubdivision
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
