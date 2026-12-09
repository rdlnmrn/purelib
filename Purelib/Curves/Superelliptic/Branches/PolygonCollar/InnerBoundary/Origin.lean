module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Location
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-! # The branch zero in its original retained inner filling -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.InnerFilling

open Gaussian.Basic (Canonical)
open Geometry.Rational.Affine
open Polynomial.Dense.Gaussian
open Polynomial.Dense.Gaussian.Linear
open Topology.Polygon.Stokes

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}

/-- Locate the branch zero in the same retained inner filling of the collar.

The original anchored inner word winds about the branch point. The location
keeps a bounded original face and the affine parameters that give zero.
-/
def locateOrigin (filled : InnerFilling polygon collar values) (word_eq : values = innerWord polygon collar)
    (winding : InnerWordWinding polygon collar) : filled.val.1.Location (0 : Canonical) := by
  let boundaryWinding (word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)) : Int :=
    ((VertexWord.boundary word).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (collar.inner edge.start) (collar.inner edge.finish)).doubledWinding).sum
  have four : boundaryWinding values = 4 :=
    (congrArg boundaryWinding word_eq).trans (winding.translated_boundary_sum polygon collar)
  exact filled.val.1.locate 0 (fun zero => (by decide : (4 : Int) ≠ 0) (four.symm.trans zero))

/-- The located branch zero and the selected face's original first vertex are joined in that face.

The segment uses the same retained ordered triangle as the location.
Its zero endpoint is the actual branch parameter, even on a filling seam.
-/
theorem origin_to_first_contains (filled : InnerFilling polygon collar values)
    (located : filled.val.1.Location (0 : Canonical)) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    let face := filled.val.1.val.faces located.1
    Triangle.Contains (collar.inner face.first) (collar.inner face.second) (collar.inner face.third)
      (line 0 (collar.inner face.first - 0) time) := by
  let face := filled.val.1.val.faces located.1
  let first := collar.inner face.first
  let second := collar.inner face.second
  let third := collar.inner face.third
  have origin : Triangle.Contains first second third 0 :=
    ⟨located.2.val.1, located.2.val.2, located.2.property.1, located.2.property.2.1, located.2.property.2.2⟩
  exact Triangle.contains_line first second third 0 first
    (filled.val.1.property.2 located.1) origin (Triangle.contains_first first second third) unit

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
