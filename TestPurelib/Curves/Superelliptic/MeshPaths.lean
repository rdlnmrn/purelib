module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Comparison
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes

open Purelib.Curves.Superelliptic.Branches
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle
open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

/-! # Superelliptic meshpaths constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Riemann.RootContinuation.RootOwnerFrames

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

section

open Purelib.RootIsolation

section

open Power.Frame.Preparation
open Region.Budget.Mesh.EdgeBank

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Region.Budget cell clearance degree}

/-- The inverse bank at the same cached lower-left fibre of an original retained leaf. -/
private abbrev LeafCoordinates (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box) : Type 1 :=
  ScalarBudget.FibreAt.Coordinates (budget := budget.data)
    (mesh.vertices.cachedAt (Gaussian.Corners.lowerLeft leaf)
      (mesh.vertices.member (budget.corners_mem member).1)).2

/-- A retained mesh constructs the complete original inverse bank at its actual cached leaf corner. -/
private def mesh_leaf_inverse (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box)
    (atLeastTwo : 2 ≤ degree.value) : LeafCoordinates mesh member :=
  ScalarBudget.FibreAt.Coordinates.ofFibre (budget := budget.data)
    (mesh.vertices.cachedAt (Gaussian.Corners.lowerLeft leaf)
      (mesh.vertices.member (budget.corners_mem member).1)).2 atLeastTwo

/-- Every rational point of the original bottom edge constructs its curve program in the same stored inverse bank. -/
private def mesh_bottom_samples (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box)
    (coordinates : LeafCoordinates mesh member) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
  let first := Gaussian.Corners.lowerLeft leaf
  let last := Gaussian.Corners.lowerRight leaf
  let source := (mesh.vertices.cachedAt first (mesh.vertices.member (budget.corners_mem member).1)).2
  let input := GeometricApproximation.exact (Rational.Affine.line first (last - first) time)
  budget.leafSamples member (Gaussian.Corners.lowerLeft_inside leaf) source coordinates sheet input
    (fun _stage => Rational.Box.contains_line (Gaussian.Corners.lowerLeft_inside leaf)
      (Gaussian.Corners.lowerRight_inside leaf) inside)

/-- The whole-edge curve program has the original equation at every rational unit parameter and sample stage. -/
private theorem mesh_bottom_curve (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box)
    (coordinates : LeafCoordinates mesh member) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((mesh_bottom_samples mesh member coordinates sheet time inside).geometric.sample stage ^
      degree.value - polynomial.eval (Rational.Affine.line (Gaussian.Corners.lowerLeft leaf)
        (Gaussian.Corners.lowerRight leaf - Gaussian.Corners.lowerLeft leaf) time)) ≤
      quarterRadius 1 stage :=
  Region.Budget.leafSamples_power_residual (mesh_bottom_samples mesh member coordinates sheet time inside) stage

/-- An actual stored move-bank position prepares the inverse bank from its same cached source fibre. -/
private def mesh_entry_coordinates (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (index : Fin bank.entries.length) :
    Entry.Coordinates mesh (bank.entries[index.val]'index.isLt) :=
  Entry.Coordinates.ofEntry budget mesh (bank.entries[index.val]'index.isLt) mesh.atLeastTwo

/-- Either original traversal constructs the complete curve program without a supplied inverse or leaf certificate. -/
private def mesh_entry_signed_samples (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (reversed : Bool) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
  Entry.signedSamples budget mesh bank entry member coordinates reversed sheet time inside

/-- The same retained point coordinate supplies every actual reading of an original edge program. -/
private theorem mesh_entry_shared_coordinate (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (retained : Entry.Samples budget mesh bank entry member coordinates sheet time inside) (stage : Nat) :
    retained.geometric.sample stage =
      (Track.Inverse.Neighborhood.CoordinateSamples.ofCoordinate retained.coordinate stage).reading := by
  rewrite [retained.geometric_eq]
  change (retained.original stage).reading = _
  rewrite [retained.original_eq]
  exact Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate_reading _ _ _ _ stage

/-- The original signed program's actual curve equation answers a finite request using its same geometric caches. -/
private def mesh_entry_curve_request (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (reversed : Bool) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (retained : Entry.SignedSamples budget mesh bank entry member coordinates reversed sheet time inside)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (Entry.SignedSamples.curve_equation retained).compare leftStart rightStart epsilon positive

/-- The original signed source program recovers its same cached endpoint and sheet in a finite comparison request. -/
private def mesh_entry_source_request (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (reversed : Bool) (sheet : Fin degree.value)
    (retained : Entry.SignedSamples budget mesh bank entry member coordinates reversed sheet 0
      (by constructor <;> decide))
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (Entry.SignedSamples.source_equivalent budget mesh bank entry member coordinates reversed sheet retained).compare
    leftStart rightStart epsilon positive

/-- The original signed target request uses the retained move's same actual target index and root program. -/
private def mesh_entry_target_request (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (reversed : Bool) (sheet : Fin degree.value)
    (retained : Entry.SignedSamples budget mesh bank entry member coordinates reversed sheet 1
      (by constructor <;> decide))
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (Entry.SignedSamples.target_equivalent budget mesh bank entry member coordinates reversed sheet retained).compare
    leftStart rightStart epsilon positive

/-- A forward endpoint joins the same retained reverse program at its actual propagated sheet.

Both sample values are constructed once from the supplied original entry,
bank and inverse coordinates. The finite comparison uses independent
observation starts and the original signed forward/backward matching.
-/
private def mesh_entry_forward_reverse_request
    (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  let incoming := (signedMatching entry false).forward sheet
  let first := mesh_entry_signed_samples budget mesh bank entry member coordinates false sheet 1
    (by constructor <;> decide)
  let last := mesh_entry_signed_samples budget mesh bank entry member coordinates true incoming 0
    (by constructor <;> decide)
  let compared := Entry.SignedSamples.endpoint_equivalent budget mesh bank entry entry member member
    coordinates coordinates false true rfl sheet first last
  compared.compare 1 4 epsilon positive

/-- A reverse endpoint joins the same retained forward program at its actual inverse sheet.

The two original sample values use the same saved inverse-coordinate bank.
The reverse matching supplies the second source sheet before a second
independent pair of finite observation requests is paid.
-/
private def mesh_entry_reverse_forward_request
    (budget : Region.Budget cell clearance degree) (mesh : budget.Mesh)
    (bank : mesh.EdgeBank) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (coordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  let incoming := (signedMatching entry true).forward sheet
  let first := mesh_entry_signed_samples budget mesh bank entry member coordinates true sheet 1
    (by constructor <;> decide)
  let last := mesh_entry_signed_samples budget mesh bank entry member coordinates false incoming 0
    (by constructor <;> decide)
  let compared := Entry.SignedSamples.endpoint_equivalent budget mesh bank entry entry member member
    coordinates coordinates true false rfl sheet first last
  compared.compare 2 5 epsilon positive

/-- Degree two prepares whole-leaf inverse banks from the same actual cubic mesh fibres. -/
private def quadratic_mesh_leaf_inverse
    (face : Neighborhoods.BranchGrid.RegularFace quadratic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quadraticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells
      budget.depth face.cell.box) :=
  mesh_leaf_inverse mesh member (by decide)

/-- Degree four retains every original cubic sheet in its whole-leaf inverse bank. -/
private def quartic_mesh_leaf_inverse
    (face : Neighborhoods.BranchGrid.RegularFace quartic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quarticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth face.cell.box) :=
  mesh_leaf_inverse mesh member (by decide)

/-- Degree five's original cubic mesh supplies the same internally paid inverse-target domain. -/
private def quintic_mesh_leaf_inverse
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quinticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth face.cell.box) :=
  mesh_leaf_inverse mesh member (by decide)

/-- The original genus-indexed quartic double cover uses its same prepared root squares for whole-leaf coordinates. -/
private def quartic_double_mesh_leaf_inverse
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩)
    (mesh : budget.Mesh) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells
      budget.depth face.cell.box) :=
  mesh_leaf_inverse mesh member (by decide)

/-- Degree two's original cubic move-bank positions construct their actual retained edge coordinate banks. -/
private def quadratic_mesh_entry_coordinates
    (face : Neighborhoods.BranchGrid.RegularFace quadratic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quadraticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) (bank : mesh.EdgeBank) (index : Fin bank.entries.length) :=
  mesh_entry_coordinates budget mesh bank index

/-- Degree four's original cubic entries prepare the same source coordinates for both traversal directions. -/
private def quartic_mesh_entry_coordinates
    (face : Neighborhoods.BranchGrid.RegularFace quartic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quarticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) (bank : mesh.EdgeBank) (index : Fin bank.entries.length) :=
  mesh_entry_coordinates budget mesh bank index

/-- Degree five's original move bank supplies the retained coordinates used by whole-edge curve requests. -/
private def quintic_mesh_entry_coordinates
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quinticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) (bank : mesh.EdgeBank) (index : Fin bank.entries.length) :=
  mesh_entry_coordinates budget mesh bank index

/-- The original quintic cubic entry pays both signed joins using one retained inverse bank.

The actual fixed curve's existing mesh and entry determine the coordinates.
Both orientation requests consume that same value and construct their own
retained endpoint sample pairs; no comparison or root bank is supplied.
-/
private def quintic_mesh_entry_signed_endpoint_requests
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance quinticCurve.toCurve.rootDegree)
    (mesh : budget.Mesh) (bank : mesh.EdgeBank)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    (sheet : Fin quinticCurve.toCurve.rootDegree.value)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  let coordinates := Entry.Coordinates.ofEntry budget mesh entry mesh.atLeastTwo
  (mesh_entry_forward_reverse_request budget mesh bank entry member coordinates sheet epsilon positive,
    mesh_entry_reverse_forward_request budget mesh bank entry member coordinates sheet epsilon positive)

/-- The genus-indexed quartic double cover uses the same retained edge-coordinate construction at its actual indices. -/
private def quartic_double_mesh_entry_coordinates
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩)
    (mesh : budget.Mesh) (bank : mesh.EdgeBank) (index : Fin bank.entries.length) :=
  mesh_entry_coordinates budget mesh bank index

end

/-- Degree two's actual cubic ordinary-cell exterior returns every original sheet without a closing input. -/
private theorem quadratic_exterior_closed
    (face : Neighborhoods.BranchGrid.RegularFace quadratic_framed_grid.bank) (sheet : Fin 3) :
    let mesh := quadratic_lifted_mesh face
    let bank := Mesh.EdgeBank.ofMesh mesh
    bank.boundary.forward sheet = sheet :=
  Mesh.EdgeBank.boundary_closed
    (Mesh.EdgeBank.ofMesh (quadratic_lifted_mesh face)) sheet

/-- Degree four's original cubic exterior closes through its retained leaf moves and computed subdivision. -/
private theorem quartic_exterior_closed
    (face : Neighborhoods.BranchGrid.RegularFace quartic_framed_grid.bank) (sheet : Fin 3) :
    let mesh := quartic_lifted_mesh face
    let bank := Mesh.EdgeBank.ofMesh mesh
    bank.boundary.forward sheet = sheet :=
  Mesh.EdgeBank.boundary_closed
    (Mesh.EdgeBank.ofMesh (quartic_lifted_mesh face)) sheet

/-- Degree five's other coprime residue retains the same actual original-sheet return law. -/
private theorem quintic_exterior_closed
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) (sheet : Fin 3) :
    let mesh := quintic_lifted_mesh face
    let bank := Mesh.EdgeBank.ofMesh mesh
    bank.boundary.forward sheet = sheet :=
  Mesh.EdgeBank.boundary_closed
    (Mesh.EdgeBank.ofMesh (quintic_lifted_mesh face)) sheet

/-- The genus-indexed quartic double cover closes its actual exterior through the same shared construction. -/
private theorem quartic_double_exterior_closed
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank) (sheet : Fin 2) :
    let mesh := quartic_double_lifted_mesh face
    let bank := Mesh.EdgeBank.ofMesh mesh
    bank.boundary.forward sheet = sheet :=
  Mesh.EdgeBank.boundary_closed
    (Mesh.EdgeBank.ofMesh (quartic_double_lifted_mesh face)) sheet

/-- A depth-one exterior preserves every subedge in counterclockwise order, including the reversed top and left. -/
private theorem exterior_walk_order :
    Rectangle.Partition.PreparedBoxBoundary.boundaryEdges 1
      (⟨0, 2, 0, 2, by decide, by decide⟩ : Rational.Box) =
      [(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 1⟩, ⟨2, 2⟩),
        (⟨2, 2⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨0, 0⟩)] := by decide

/-- Degree two selects its same original signed cache entries for the actual complete exterior. -/
private def quadratic_exterior_entries
    (face : Neighborhoods.BranchGrid.RegularFace quadratic_framed_grid.bank) :=
  (Mesh.EdgeBank.ofMesh (quadratic_lifted_mesh face)).exteriorEntries

/-- Degree four's ordered exterior selection retains the actual original cubic move entries. -/
private def quartic_exterior_entries
    (face : Neighborhoods.BranchGrid.RegularFace quartic_framed_grid.bank) :=
  (Mesh.EdgeBank.ofMesh (quartic_lifted_mesh face)).exteriorEntries

/-- Degree five's other coprime residue selects the same complete original signed exterior spine. -/
private def quintic_exterior_entries
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) :=
  (Mesh.EdgeBank.ofMesh (quintic_lifted_mesh face)).exteriorEntries

/-- The genus-indexed double cover uses the same original-entry exterior selector. -/
private def quartic_double_exterior_entries
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank) :=
  (Mesh.EdgeBank.ofMesh (quartic_double_lifted_mesh face)).exteriorEntries

/-- Every selected exterior retains its complete geometric order, occurrence count and original move bank. -/
private theorem ordinary_exterior_readback
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Preparation.Region.Budget cell clearance degree} {mesh : budget.Mesh}
    (bank : Mesh.EdgeBank mesh) :
    bank.exteriorEntries.map (fun selected =>
        Mesh.EdgeBank.signedKey selected.1 selected.2) =
      Rectangle.Partition.PreparedBoxBoundary.boundaryEdges budget.depth cell.box ∧
    bank.exteriorEntries.length = 4 * 2 ^ budget.depth ∧
    ∀ selected ∈ bank.exteriorEntries, selected.1 ∈ bank.entries :=
  ⟨bank.exteriorEntries_keys, bank.exteriorEntries_length, bank.exteriorEntries_mem⟩

/-- Degree two constructs all indexed cubic exterior paths from its original ordinary-cell mesh. -/
private def quadratic_indexed_exterior
    (face : Neighborhoods.BranchGrid.RegularFace quadratic_framed_grid.bank) :=
  Mesh.EdgeBank.Exterior.ofBank
    (Mesh.EdgeBank.ofMesh (quadratic_lifted_mesh face))

/-- Degree four materializes the same cached occurrence spine for every original cubic sheet path. -/
private def quartic_indexed_exterior
    (face : Neighborhoods.BranchGrid.RegularFace quartic_framed_grid.bank) :=
  Mesh.EdgeBank.Exterior.ofBank
    (Mesh.EdgeBank.ofMesh (quartic_lifted_mesh face))

/-- Degree five's other coprime residue constructs closed indexed paths on the same original vertex bank. -/
private def quintic_indexed_exterior
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) :=
  Mesh.EdgeBank.Exterior.ofBank
    (Mesh.EdgeBank.ofMesh (quintic_lifted_mesh face))

/-- The genus-indexed double cover constructs its original-sheet indexed exteriors through the same API. -/
private def quartic_double_indexed_exterior
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank) :=
  Mesh.EdgeBank.Exterior.ofBank
    (Mesh.EdgeBank.ofMesh (quartic_double_lifted_mesh face))

/-- Every retained original-sheet exterior has exact indexed closure, complete coordinate order and edge count. -/
private theorem ordinary_indexed_exterior_readback
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Preparation.Region.Budget cell clearance degree} {mesh : budget.Mesh}
    {bank : Mesh.EdgeBank mesh}
    (exterior : Mesh.EdgeBank.Exterior bank) (sheet : Fin degree.value) :
    PathBoundary.PathEndpoints
        Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
        (exterior.paths sheet)
        (mesh.vertices.index (Gaussian.Corners.lowerLeft cell.box) exterior.anchorMember sheet)
        (mesh.vertices.index (Gaussian.Corners.lowerLeft cell.box) exterior.anchorMember sheet) ∧
      (exterior.paths sheet).map (fun edge => (mesh.vertices.coordinate edge.start,
        mesh.vertices.coordinate edge.finish)) = Rectangle.Partition.PreparedBoxBoundary.boundaryEdges
          budget.depth cell.box ∧
      (exterior.paths sheet).length = 4 * 2 ^ budget.depth ∧ exterior.matching.forward sheet = sheet :=
  ⟨exterior.paths_closed sheet, exterior.paths_coordinates sheet, exterior.paths_length sheet,
    exterior.matching_closed sheet⟩

/-- The actual quintic path closes at its original product-indexed coordinate and original sheet label. -/
private theorem quintic_indexed_exterior_closed
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) (sheet : Fin 3) :
    let mesh := quintic_lifted_mesh face
    let exterior := quintic_indexed_exterior face
    PathBoundary.PathEndpoints
      Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      (exterior.paths sheet)
      (mesh.vertices.index (Gaussian.Corners.lowerLeft face.cell.box) exterior.anchorMember sheet)
      (mesh.vertices.index (Gaussian.Corners.lowerLeft face.cell.box) exterior.anchorMember sheet) :=
  (quintic_indexed_exterior face).paths_closed sheet

/-- Every cached original-sheet path family has the actual retained mesh boundary's complete primitive reading. -/
private theorem ordinary_indexed_exterior_boundary
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Preparation.Region.Budget cell clearance degree} {mesh : budget.Mesh}
    {bank : Mesh.EdgeBank mesh}
    (exterior : Mesh.EdgeBank.Exterior bank)
    (primitive : Fin mesh.vertices.count → Stokes.PrimitivePoint) :
    sumFin (fun sheet : Fin degree.value =>
      Stokes.edgeListArea primitive (exterior.paths sheet)) =
      Stokes.edgeListArea primitive mesh.triangulation.boundary :=
  exterior.paths_area_eq_boundary primitive

/-- The quintic paths compare to the original indexed mesh boundary for arbitrary sheet-dependent primitive values. -/
private theorem quintic_indexed_exterior_boundary
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (primitive : Fin (quintic_lifted_mesh face).vertices.count → Stokes.PrimitivePoint) :
    sumFin (fun sheet : Fin 3 =>
      Stokes.edgeListArea primitive ((quintic_indexed_exterior face).paths sheet)) =
      Stokes.edgeListArea primitive (quintic_lifted_mesh face).triangulation.boundary :=
  (quintic_indexed_exterior face).paths_area_eq_boundary primitive

/-- The original genus-indexed double cover retains the same complete two-sheet indexed boundary reading. -/
private theorem quartic_double_indexed_exterior_boundary
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (primitive : Fin (quartic_double_lifted_mesh face).vertices.count → Stokes.PrimitivePoint) :
    sumFin (fun sheet : Fin 2 =>
      Stokes.edgeListArea primitive ((quartic_double_indexed_exterior face).paths sheet)) =
      Stokes.edgeListArea primitive (quartic_double_lifted_mesh face).triangulation.boundary :=
  (quartic_double_indexed_exterior face).paths_area_eq_boundary primitive

/-- Actual stored exterior paths construct their exact original mesh-boundary incidence and complete edge count. -/
private theorem ordinary_indexed_exterior_incidence
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Preparation.Region.Budget cell clearance degree} {mesh : budget.Mesh}
    {bank : Mesh.EdgeBank mesh}
    (exterior : Mesh.EdgeBank.Exterior bank) :
    Stokes.EdgeReordering exterior.edges mesh.triangulation.boundary ∧
      Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences mesh.triangulation.faces)
        (exterior.edges ++ Stokes.pairedEdgeOccurrences mesh.triangulation.internalEdges) ∧
      exterior.edges.length = degree.value * (4 * 2 ^ budget.depth) ∧
      mesh.triangulation.boundary.length = degree.value * (4 * 2 ^ budget.depth) :=
  ⟨exterior.edges_reordering, exterior.incidence, exterior.edges_length, exterior.boundary_length⟩

/-- The quintic cubic paths retain an exact occurrence correspondence with their same original mesh boundary. -/
private theorem quintic_indexed_exterior_reordering
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) :
    Stokes.EdgeReordering (quintic_indexed_exterior face).edges
      (quintic_lifted_mesh face).triangulation.boundary :=
  (quintic_indexed_exterior face).edges_reordering

/-- The original double cover constructs its boundary occurrence certificate without a supplied match. -/
private theorem quartic_double_indexed_exterior_reordering
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank) :
    Stokes.EdgeReordering (quartic_double_indexed_exterior face).edges
      (quartic_double_lifted_mesh face).triangulation.boundary :=
  (quartic_double_indexed_exterior face).edges_reordering

/-- Two independently constructed quintic cubic cell meshes construct their endpoint classifications and move agreement.

Only the original geometric endpoint equalities are supplied. Both root-frame
comparisons are materialized from the same retained endpoint fibres, and the
actual cached edge bijections commute with their original classifications.
-/
private def quintic_independent_edge_comparison
    (firstFace lastFace : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (firstMesh : (Preparation.Region.Budget.ofCell firstFace.cell firstFace.clearance
      ⟨3, by decide⟩).Mesh)
    (lastMesh : (Preparation.Region.Budget.ofCell lastFace.cell lastFace.clearance
      ⟨3, by decide⟩).Mesh)
    (first : Mesh.EdgeBank.Entry firstMesh.vertices)
    (last : Mesh.EdgeBank.Entry lastMesh.vertices)
    (source_eq : first.first = last.first) (target_eq : first.last = last.last) :
    Sigma.{1, 1} fun (source : OccurrenceFrame.Comparison
      (firstMesh.vertices.cachedAt first.first first.firstMember).2.frame
      (lastMesh.vertices.cachedAt first.first (source_eq.symm ▸ last.firstMember)).2.frame) =>
    Subtype.{2} fun (target : OccurrenceFrame.Comparison
      (firstMesh.vertices.cachedAt first.last first.lastMember).2.frame
      (lastMesh.vertices.cachedAt first.last (target_eq.symm ▸ last.lastMember)).2.frame) =>
      ∀ sheet, target.target (first.matching.forward sheet) = last.matching.forward (source.target sheet) :=
  let source := OccurrenceFrame.Comparison.ofFrames
    (firstMesh.vertices.cachedAt first.first first.firstMember).2.frame
    (lastMesh.vertices.cachedAt first.first (source_eq.symm ▸ last.firstMember)).2.frame
  let target := OccurrenceFrame.Comparison.ofFrames
    (firstMesh.vertices.cachedAt first.last first.lastMember).2.frame
    (lastMesh.vertices.cachedAt first.last (target_eq.symm ▸ last.lastMember)).2.frame
  ⟨source, target, first.matching_comparison last source_eq target_eq source target⟩

/-- Original quartic double-cover meshes construct opposite edge agreement through their independently retained fibres.

The two endpoint frame classifications are constructed internally. The
opposite cached move returns the original source classification after the
actual first move and target comparison, without a supplied inverse law.
-/
private def quartic_double_independent_opposite_comparison
    (firstFace lastFace : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (firstMesh : (Preparation.Region.Budget.ofCell firstFace.cell firstFace.clearance
      ⟨2, by decide⟩).Mesh)
    (lastMesh : (Preparation.Region.Budget.ofCell lastFace.cell lastFace.clearance
      ⟨2, by decide⟩).Mesh)
    (first : Mesh.EdgeBank.Entry firstMesh.vertices)
    (last : Mesh.EdgeBank.Entry lastMesh.vertices)
    (source_eq : first.first = last.last) (target_eq : first.last = last.first) :
    Sigma.{1, 1} fun (source : OccurrenceFrame.Comparison
      (firstMesh.vertices.cachedAt first.first first.firstMember).2.frame
      (lastMesh.vertices.cachedAt first.first
        (source_eq.symm ▸ last.lastMember)).2.frame) =>
    Subtype.{2} fun (target : OccurrenceFrame.Comparison
      (firstMesh.vertices.cachedAt first.last first.lastMember).2.frame
      (lastMesh.vertices.cachedAt first.last
        (target_eq.symm ▸ last.firstMember)).2.frame) =>
      ∀ sheet, last.matching.forward (target.target (first.matching.forward sheet)) = source.target sheet :=
  first.compareOpposite false last false (by decide) (Prod.ext target_eq.symm source_eq.symm)

end

end

end TestPurelib.Curves.Superelliptic.Inputs
