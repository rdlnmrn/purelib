module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary.Origin
public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Insertion
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic

/-! # Strict face and internal diagonal positions of the original branch zero -/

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
open Geometry.Rational.Polygon
open Data.Fin.Cyclic
open Data.List
open Topology.Polygon.Stokes

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}

/-- Classify the retained branch origin against its actual ear face and inner word.

The original zero location supplies the affine clocks. The outside-cap
certificate excludes zero on the same anchored boundary word, and the
ear execution identifies each selected face corner with a vertex of that
word. Both alternatives therefore keep their original ear owners.
-/
def prepareOriginSite (filled : InnerFilling polygon collar values) (word_eq : values = innerWord polygon collar)
    (located : filled.val.1.Location (0 : Canonical)) (inner : InnerCap overlaps)
    (outside : OutsideInnerCap polygon collar inner) : filled.val.1.InsertionSite (0 : Canonical) located := by
  let mesh := filled.val.1.val
  let positive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let point (word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
      (position : Fin (collar.count - 3 + 3)) (time : Fraction.Rational) :=
    Boundary.point positive (fun index => collar.inner (word index)) position time
  have avoidWord (position : Fin (collar.count - 3 + 3)) (time : Fraction.Rational)
      (unit : 0 ≤ time ∧ time ≤ 1) : point values position time ≠ 0 :=
    Eq.mpr (congrArg (fun word => point word position time ≠ 0) word_eq)
      (outside.inner_word_avoids_zero polygon collar inner position time unit)
  have avoidBoundary (edge : OrientedEdge polygon.joinedReadings.length) (member : edge ∈ mesh.boundary)
      (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
      line (collar.inner edge.start) (collar.inner edge.finish - collar.inner edge.start) time ≠ 0 := by
    let border (position : Fin (collar.count - 3 + 3)) : OrientedEdge polygon.joinedReadings.length :=
      ⟨values position, values (Successor.cyclicSuccessor positive position)⟩
    have boundaryRead : mesh.boundary = List.ofFn border :=
      filled.val.1.property.1.trans (VertexWord.boundary_eq_ofFn positive values)
    have present : edge ∈ List.ofFn border := boundaryRead ▸ member
    obtain ⟨position, same⟩ := OfFn.Basic.mem_ofFn.mp present
    have avoided := avoidWord position time unit
    exact same ▸ avoided
  have avoidVertex (position : Fin (collar.count - 3 + 3)) : (0 : Canonical) ≠ collar.inner (values position) :=
    fun equality => avoidWord position 0 (by decide)
      ((Boundary.point_zero positive (fun index => collar.inner (values index)) position).trans equality.symm)
  let face := mesh.faces located.1
  have avoidCorners : (0 : Canonical) ≠ collar.inner face.first ∧
      (0 : Canonical) ≠ collar.inner face.second ∧ (0 : Canonical) ≠ collar.inner face.third := by
    obtain ⟨first, second, third, same⟩ := filled.val.2.face_vertices_supported located.1
    change mesh.faces located.1 = _ at same
    change (0 : Canonical) ≠ collar.inner (mesh.faces located.1).first ∧
      (0 : Canonical) ≠ collar.inner (mesh.faces located.1).second ∧
      (0 : Canonical) ≠ collar.inner (mesh.faces located.1).third
    rewrite [same]
    exact ⟨avoidVertex first, avoidVertex second, avoidVertex third⟩
  exact filled.val.1.prepareInsertionSite (0 : Canonical) located avoidBoundary avoidCorners

/-- Insert using the original located origin and the transferred outside certificate. -/
def insertOrigin (filled : InnerFilling polygon collar values) (word_eq : values = innerWord polygon collar)
    (located : filled.val.1.Location (0 : Canonical)) (inner : InnerCap overlaps)
    {before : Collar polygon directions} (same : before = collar) (outside : OutsideInnerCap polygon before inner) :
    filled.val.1.LocatedInsertion (0 : Canonical) :=
  let site := prepareOriginSite filled word_eq located inner
    (Eq.mp (congrArg (fun actual => OutsideInnerCap polygon actual inner) same) outside)
  filled.val.1.insertWithSite (0 : Canonical) located site

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
