module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Deformation
import Purelib.Geometry.Rational.Affine

/-! # Deform a two-piece path in its original ordinary source face -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitiveContacts.SourceEdge (UnitClocks halfTime)

/-- Transport a retained dependent reading across equality of its two bounded clocks. -/
private def castClocks {family : UnitClocks → Type 1} {before after : UnitClocks}
    (same : before = after) (value : family before) : family after :=
  Eq.mp (congrArg family same) value

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Purelib.Data.Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Read either deformed piece in its exact original face, leaf and sheet.

The polygon starts and finishes at the retained signed source corners.
At all intermediate deformation amounts the same face query prepares
the geometric outputs from the same retained inverse bank.
-/
public def prepareSourceDeformation (retained : Coordinates refined) (assembly : Incidence meshes)
    (source : SourceEdge assembly.count) (middle : UnitClocks) (last : Bool) (amount time : Rational)
    (amountUnit : 0 ≤ amount ∧ amount ≤ 1) (unit : 0 ≤ time ∧ time ≤ 1) :
    let clocks := source.deformClocks middle last amount time amountUnit unit
    FaceQuery refined retained assembly source.source
      clocks.val.1 clocks.val.2 clocks.property.1 clocks.property.2 :=
  let clocks := source.deformClocks middle last amount time amountUnit unit
  prepareFace refined retained assembly source.source clocks.val.1 clocks.val.2 clocks.property.1 clocks.property.2

/-- Read the actual terminal deformation query at its corresponding original signed half clock.

Only its two clock indices are transported. The resulting source query
holds the actual same original input and inverse data prepared in the
selected face at deformation amount one.
-/
public def deformedSourceSide (retained : Coordinates refined) (assembly : Incidence meshes)
    (source : SourceEdge assembly.count) (middle : UnitClocks) (last : Bool)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let half := halfTime last time unit
    SourceQuery refined retained assembly source half.val half.property :=
  let Family (clocks : UnitClocks) : Type 1 := FaceQuery refined retained assembly source.source
    clocks.val.1 clocks.val.2 clocks.property.1 clocks.property.2
  let before := source.deformClocks middle last 1 time (by decide) unit
  let half := halfTime last time unit
  let after := source.unitClocks half.val half.property
  let same : before = after := source.deformClocks_one middle last time unit
  let prepared : Family before := prepareSourceDeformation retained assembly source middle last 1 time
    (by decide) unit
  let terminal : Family after := castClocks (family := Family) same prepared
  terminal

/-- Each terminal piece reads the original physical side at its retained signed half clock. -/
public theorem deformedSourceSide_sample (retained : Coordinates refined) (assembly : Incidence meshes)
    (source : SourceEdge assembly.count) (middle : UnitClocks) (last : Bool)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    let projected := source.project assembly.triangulation.faces
    let half := halfTime last time unit
    (deformedSourceSide retained assembly source middle last time unit).get.input.sample stage =
      line (vertices.coordinate projected.start)
        (vertices.coordinate projected.finish - vertices.coordinate projected.start) half.val :=
  source_input_sample refined (deformedSourceSide retained assembly source middle last time unit) stage

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
