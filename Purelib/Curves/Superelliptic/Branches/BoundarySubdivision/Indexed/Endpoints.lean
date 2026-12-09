module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Exact endpoint clocks of the same saved normalized child intervals. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {originalGrid : BranchGrid neighborhoods higher}
  {domains : ChartDomains originalGrid} {faces : PuncturedFaces domains.val.bank}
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested}

namespace RefinedEntry

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- The retained child reads the same original dyadic word at its unchanged native position. -/
private theorem interval_dyadic (entry : RefinedEntry polygon extra saved)
    (bound : entry.index.val < (Subdivision.dyadicEdges extra entry.parent.original.2.left
      entry.parent.original.2.right).length) :
    entry.interval = (Subdivision.dyadicEdges extra entry.parent.original.2.left
      entry.parent.original.2.right)[entry.index.val]'bound :=
  entry.interval_eq.trans (getElem_congr entry.parent.children_eq rfl
    (entry.index.isLt.trans_eq entry.parent.count_eq))

/-- The first saved child starts at the original local time zero. -/
public theorem left_zero (entry : RefinedEntry polygon extra saved) (initial : entry.index.val = 0) :
    entry.left = 0 := by
  have bound := (entry.index.isLt.trans_eq entry.parent.count_eq).trans_eq
    (congrArg List.length entry.parent.children_eq)
  have selected := (interval_dyadic entry bound).trans
    (getElem_congr (Eq.refl (Subdivision.dyadicEdges extra entry.parent.original.2.left
      entry.parent.original.2.right)) initial bound)
  have first := Subdivision.dyadicEdges_first extra entry.parent.original.2.left
    entry.parent.original.2.right (initial.symm.trans_lt bound)
  have endpoint := (congrArg Subdivision.ParameterEdge.left selected).trans first
  have normalize (origin inverse : Fraction.Rational) : (origin - origin) * inverse = 0 := by ring1
  exact entry.left_eq.trans
    ((congrArg (fun point : Subdivision.Endpoint =>
      (point.parameter - entry.parent.original.2.left.parameter) * entry.parent.inverse) endpoint).trans
        (normalize entry.parent.original.2.left.parameter entry.parent.inverse))

/-- The final saved child finishes at the original local time one. -/
public theorem right_one (entry : RefinedEntry polygon extra saved)
    (final : entry.index.val + 1 = entry.parent.count) : entry.right = 1 := by
  have bound := (entry.index.isLt.trans_eq entry.parent.count_eq).trans_eq
    (congrArg List.length entry.parent.children_eq)
  have finalWord := final.trans
    (entry.parent.count_eq.trans (congrArg List.length entry.parent.children_eq))
  have selected := interval_dyadic entry bound
  have last := Subdivision.dyadicEdges_last extra entry.parent.original.2.left
    entry.parent.original.2.right entry.index.val bound finalWord
  have endpoint := (congrArg Subdivision.ParameterEdge.right selected).trans last
  exact entry.right_eq.trans
    ((congrArg (fun point : Subdivision.Endpoint =>
      (point.parameter - entry.parent.original.2.left.parameter) * entry.parent.inverse) endpoint).trans
        ((congrArg₂ (fun width inverse : Fraction.Rational => width * inverse)
          entry.parent.width_eq.symm entry.parent.inverse_eq).trans
            (Fraction.Field.mul_inv_cancel entry.parent.width entry.parent.width_pos.ne')))

/-- Consecutive saved children of the same original parent share their normalized clock.

The two retained child indices select adjacent intervals of the same
original dyadic word. Their endpoint and shared normalization are read
from the existing parent caches.
-/
public theorem right_eq_left_of_adjacent (first last : RefinedEntry polygon extra saved)
    (sameRow : first.parent.index = last.parent.index) (next : first.index.val + 1 = last.index.val) :
    first.right = last.left := by
  let Original := boundary.LiftedOccurrence identified × Subdivision.ParameterEdge
  let word (original : Original) := Subdivision.dyadicEdges extra original.2.left original.2.right
  have sameParent : first.parent.original = last.parent.original :=
    first.parent.original_subdivision.trans
      ((congrArg (subdivision polygon) sameRow).trans last.parent.original_subdivision.symm)
  have sameWord := congrArg word sameParent
  have firstBound := (first.index.isLt.trans_eq first.parent.count_eq).trans_eq
    (congrArg List.length first.parent.children_eq)
  have lastBound := (last.index.isLt.trans_eq last.parent.count_eq).trans_eq
    (congrArg List.length last.parent.children_eq)
  have nextBound : first.index.val + 1 < (word first.parent.original).length :=
    (next.trans_lt lastBound).trans_eq (congrArg List.length sameWord).symm
  have endpoint := Subdivision.dyadicEdges_adjacent extra first.parent.original.2.left
    first.parent.original.2.right first.index.val firstBound nextBound
  have firstRead := congrArg Subdivision.ParameterEdge.right (interval_dyadic first firstBound)
  have lastRead := congrArg Subdivision.ParameterEdge.left ((interval_dyadic last lastBound).trans
    (getElem_congr sameWord.symm next.symm lastBound))
  have point := congrArg Subdivision.Endpoint.parameter (firstRead.trans (endpoint.trans lastRead.symm))
  have origin := congrArg (fun original : Original => original.2.left.parameter) sameParent
  have width : first.parent.width = last.parent.width := first.parent.width_eq.trans
    ((congrArg (fun original : Original => original.2.right.parameter - original.2.left.parameter)
      sameParent).trans last.parent.width_eq.symm)
  have inverse : first.parent.inverse = last.parent.inverse := first.parent.inverse_eq.trans
    ((congrArg (fun value : Fraction.Rational => value⁻¹) width).trans last.parent.inverse_eq.symm)
  exact first.right_eq.trans (((congrArg₂ (fun value scale : Fraction.Rational => value * scale)
    (congrArg₂ (fun value start : Fraction.Rational => value - start) point origin) inverse)).trans last.left_eq.symm)

end RefinedEntry

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
