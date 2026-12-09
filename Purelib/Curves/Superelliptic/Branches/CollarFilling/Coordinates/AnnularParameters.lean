module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
import Purelib.Riemann.Branches.ClearSheetContinuation

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Unit parameters of the original annular cap triangles

Front fans use their saved native child. The unchanged second triangle
uses its original strip parameters.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

/-- Read the annular coefficients from an original path-indexed cap.

The selected case uses the same retained child or original second strip
triangle and the supplied unit clocks.
-/
private def annularParametersAt
    {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (position : Fin.Family.Coordinate collar.count (fun _ => cap.interior + 2))
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    {parameters : Fraction.Rational × Fraction.Rational //
      (0 ≤ parameters.1 ∧ parameters.1 ≤ 1) ∧ (0 ≤ parameters.2 ∧ parameters.2 ≤ 1)} :=
  let subdivision := cap.subdivisionTail
  let interior := cap.interior
  addCases (leftSize := interior + 1) (rightSize := 1)
    (Alpha := {parameters : Fraction.Rational × Fraction.Rational //
      (0 ≤ parameters.1 ∧ parameters.1 ≤ 1) ∧ (0 ≤ parameters.2 ∧ parameters.2 ≤ 1)})
    (fun fan : Fin (interior + 1) =>
      let entry := OuterSubdivision.entryAtCode
        (sheets := sheets) (DegreeShape := DegreeShape) (curve := curve) (neighborhoods := neighborhoods)
        (higher := higher) (original := original) (domains := domains) (faces := faces)
        (frames := frames) (edges := edges) (cells := cells) (refined := refined) (exteriors := exteriors)
        (neighbors := neighbors) (hole := hole) (sewing := sewing) (vertices := vertices)
        (identified := identified) (boundary := boundary) (continuations := continuations) (lifted := lifted)
        (baseSheet := base) (cycle := cycle) (start := start) (requested := requested)
        (overlaps := overlaps) (path := path) (extra := common - path.sampling.depth) (saved := subdivision.saved)
        polygon collar.count collar.count_eq
        (interior + 1) cap.stages.interior.property
        subdivision.indexed.val subdivision.indexed.property (Code.encode position.1 fan.rev)
      ⟨outerTriangleParameters entry.left entry.right outer inner,
        outerTriangleParameters_unit (left := entry.left) (right := entry.right)
          (outer := outer) (inner := inner) entry.bounds.1 entry.bounds.2.1 outerUnit innerUnit⟩)
    (fun _last : Fin 1 =>
      ⟨stripParameters 1 outer inner, stripParameters_unit 1 (outer := outer) (inner := inner) outerUnit innerUnit⟩)
    position.2

/-- Construct the unit time and fibre of the original saved annular triangle.

A front fan reads the same full child entry at native index fan.rev.
The last row face is the unchanged original second triangle. No point,
reading bank, host, spatial subdivision or label cache is prepared here.
-/
def annularParameters
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (position : Fin.Family.Coordinate G.collar.count (fun _ => cap.interior + 2))
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    {parameters : Fraction.Rational × Fraction.Rational //
      (0 ≤ parameters.1 ∧ parameters.1 ≤ 1) ∧ (0 ≤ parameters.2 ∧ parameters.2 ≤ 1)} :=
  annularParametersAt (path := G.retainedPath)
    (polygon := G.polygon) (collar := G.collar)
    cap position outer inner outerUnit innerUnit

/-- The original generated scalar pair on a front fan reads that same saved child's clocks. -/
theorem annularParameters_fan
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    let subdivision := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      subdivision.indexed.val subdivision.indexed.property (Code.encode index fan.rev)
    (annularParameters G cap ⟨index, fan.castSucc⟩ outer inner outerUnit innerUnit).val =
      outerTriangleParameters entry.left entry.right outer inner := by
  unfold annularParameters annularParametersAt
  exact congrArg Subtype.val (addCases_left _ _ fan)

/-- The original generated scalar pair on the unchanged row face is the original second strip triangle. -/
theorem annularParameters_second
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    (annularParameters G cap ⟨index, Fin.last (cap.interior + 1)⟩ outer inner outerUnit innerUnit).val =
      stripParameters 1 outer inner := by
  have last : Fin.last (cap.interior + 1) =
      Fin.natAdd (cap.interior + 1) (⟨0, by decide⟩ : Fin 1) := Fin.ext rfl
  have selected := congrArg
    (fun face : Fin (cap.interior + 2) =>
      (annularParameters G cap ⟨index, face⟩ outer inner outerUnit innerUnit).val) last
  apply selected.trans
  unfold annularParameters annularParametersAt
  exact congrArg Subtype.val (addCases_right _ _ (⟨0, by decide⟩ : Fin 1))

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
