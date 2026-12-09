module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Restaging
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Data.Nat.Order

/-! # Restaging an original assembled ordinary source on its retained sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Curve.RowPolynomials.BoundaryPrimitive (restaged_increment_le)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

/-- Transport only the stored query index through its exact arithmetic decode. -/
private def atPosition {cell : Fin faces.regulars.length}
    {before after : Mesh.Coordinates.FaceIndex (coordinates.get cell)}
    {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Mesh.Coordinates.QueryAt _ (refined.mesh cell) (coordinates.get cell) before
      outer inner outerUnit innerUnit)
    (same : before = after) :
    Mesh.Coordinates.QueryAt _ (refined.mesh cell) (coordinates.get cell) after outer inner outerUnit innerUnit :=
  same ▸ query

/-- Changing the index by its arithmetic readback preserves the exact original input sample. -/
private theorem atPosition_input_sample {cell : Fin faces.regulars.length}
    {before after : Mesh.Coordinates.FaceIndex (coordinates.get cell)}
    {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Mesh.Coordinates.QueryAt _ (refined.mesh cell) (coordinates.get cell) before
      outer inner outerUnit innerUnit)
    (same : before = after) :
    (atPosition query same).input.sample 0 = query.input.sample 0 := by
  cases same
  rfl

set_option cleanup.letToHave false in
/-- Compare the two paid stages on the same original directed ordinary source.

The source selects the same cell, sheet, leaf and ordered corners in both
tables. Each point of the directed chord uses the original source query
at its two native clocks. Both payments share one observation of that
query above their individual numerical floors.
-/
public theorem source_increment_restaged_le {earlierTolerance laterTolerance : Rational}
    {earlierPaid : LeafRefinements models earlierTolerance} {laterPaid : LeafRefinements models laterTolerance}
    (earlier : LeafPrimitives rows models earlierPaid.stage) (later : LeafPrimitives rows models laterPaid.stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    let selected := Coordinates.sourcePosition refined coordinates assembly source
    let retained := (((models.get selected.1).get selected.2.1).get selected.2.2.1).2.val
    ∀ (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound),
      let projected := source.project assembly.triangulation.faces
      normSq (source.increment (later.cornerValues assembly) - source.increment (earlier.cornerValues assembly)) ≤
        4 * bounds.2.2.val * (earlierTolerance + laterTolerance) *
          normSq (vertices.coordinate projected.finish - vertices.coordinate projected.start) := by
  intro selected retained bounds projected
  let cell := selected.1
  let mesh := refined.mesh cell
  let bank := coordinates.get cell
  let position := selected.2
  let first := ((earlier.get cell).get position.1).get position.2.1
  let last := ((later.get cell).get position.1).get position.2.1
  let firstPaid := earlierPaid.get cell position
  let lastPaid := laterPaid.get cell position
  let observation := Nat.max firstPaid.clock.stage lastPaid.clock.stage
  let origin := vertices.coordinate projected.start
  let finish := vertices.coordinate projected.finish
  let clocks (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
      {outer : Rational // 0 ≤ outer ∧ outer ≤ 1} × {inner : Rational // 0 ≤ inner ∧ inner ≤ 1} :=
    (⟨(source.clocks time).1, (source.clocks_unit unit).1⟩, ⟨(source.clocks time).2, (source.clocks_unit unit).2⟩)
  let query (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
    Coordinates.prepareSource refined coordinates assembly source time unit
  have positionRead (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
      (query time unit).position = position :=
    (Mesh.Coordinates.decode_encode mesh bank (query time unit).position).symm.trans
      (congrArg (Mesh.Coordinates.decode mesh bank) (query time unit).position_eq)
  let nearby (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
    atPosition (query time unit).get (positionRead time unit)
  have read (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
      (nearby time unit).input.sample 0 = Affine.line origin (finish - origin) time :=
    (atPosition_input_sample (query time unit).get (positionRead time unit)).trans
      (Coordinates.source_input_sample refined (query time unit) 0)
  have gap := restaged_increment_le first last bounds firstPaid lastPaid
    (earlierPaid.get_le_stage cell position) (laterPaid.get_le_stage cell position)
    observation (Nat.Order.le_max_left _ _) (Nat.Order.le_max_right _ _) origin finish
    (models.assembled_corner_inside assembly ordered source.source source.first)
    (models.assembled_corner_inside assembly ordered source.source source.last)
    position.2.2 clocks nearby read
  exact (congrArg₂ (fun last first : Canonical => normSq (last - first))
    (later.source_increment assembly source) (earlier.source_increment assembly source)).trans_le gap

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
