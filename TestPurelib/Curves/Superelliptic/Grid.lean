module

public import TestPurelib.Curves.Superelliptic.Charts
import TestPurelib.Curves.Superelliptic.Inputs
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Faces
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
public import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Neighborhood
public import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Corners
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
public import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
public import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib.Curves.Superelliptic.Branches
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Power.Frame.Preparation

/-! # Superelliptic grid constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

section

open Purelib.RootIsolation

/-- Construct a common coordinate neighborhood from the original curve fibre and one polynomial observation. -/
private def polynomial_power_neighborhood
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (point : Gaussian.Basic.Canonical) (nonzero : polynomial.eval point ≠ 0) :
    (frame : Power.Frame nonzero degree) ×
      Power.Frame.Neighborhood (site := ObservationNeighborhood.ofPoint polynomial 0 point nonzero) frame :=
  let site := ObservationNeighborhood.ofPoint polynomial 0 point nonzero
  let frame := Power.Frame.ofParameter nonzero degree atLeastTwo
  ⟨frame, Power.Frame.Neighborhood.ofFrame site frame atLeastTwo⟩

/-- Genus zero retains a computed positive coordinate neighborhood of every original cubic fibre. -/
private def linear_power_neighborhood := polynomial_power_neighborhood linearCurve.polynomial
  linearCurve.toCurve.rootDegree linearCurve.toCurve.sheetsAtLeastTwo

/-- Degree two computes the common coordinate budget from its same original three-root frame. -/
private def quadratic_power_neighborhood := polynomial_power_neighborhood quadraticCurve.polynomial
  quadraticCurve.toCurve.rootDegree quadraticCurve.toCurve.sheetsAtLeastTwo

/-- Degree four's original frame supplies all entries of its retained positive-radius neighborhood. -/
private def quartic_power_neighborhood := polynomial_power_neighborhood quarticCurve.polynomial
  quarticCurve.toCurve.rootDegree quarticCurve.toCurve.sheetsAtLeastTwo

/-- Degree five uses the same whole-coordinate budget in the other coprime residue class. -/
private def quintic_power_neighborhood := polynomial_power_neighborhood quinticCurve.polynomial
  quinticCurve.toCurve.rootDegree quinticCurve.toCurve.sheetsAtLeastTwo

/-- The original genus-indexed double cover uses the same common power-frame neighborhood constructor. -/
private def quartic_double_power_neighborhood := polynomial_power_neighborhood quarticDoubleCurve.polynomial
  ⟨2, by decide⟩ (by decide)

/-- Every actual affine sample pays all original root clearances, including interior polynomial evaluations. -/
private theorem power_neighborhood_line_budget
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {degree : Nat.Positive.RootDegree} {site : ObservationNeighborhood polynomial 0}
    {nonzero : polynomial.eval site.center ≠ 0} {frame : Power.Frame nonzero degree}
    (neighborhood : Power.Frame.Neighborhood frame) {start finish : Gaussian.Basic.Canonical}
    (startInside : neighborhood.box.Contains start) (finishInside : neighborhood.box.Contains finish)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    polynomial.eval (Rational.Affine.line start (finish - start) parameter) ≠ 0 ∧
      Power.Frame.MoveSmall frame (polynomial.eval (Rational.Affine.line start (finish - start) parameter)) :=
  ⟨neighborhood.parameter_nonzero (neighborhood.line_inside startInside finishInside inside),
    neighborhood.line_movement_small startInside finishInside inside⟩

/-- A computed corner endpoint constructs every original root's target matching without supplied movement evidence. -/
private def power_neighborhood_corner_move
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {degree : Nat.Positive.RootDegree} {site : ObservationNeighborhood polynomial 0}
    {nonzero : polynomial.eval site.center ≠ 0} {frame : Power.Frame nonzero degree}
    (neighborhood : Power.Frame.Neighborhood frame) (separated : Power.Frame.InitialSeparated frame) :
    (target : Power.Frame.Realization
      (polynomial.eval ⟨neighborhood.box.xUpper, neighborhood.box.yUpper⟩) degree) ×
      Power.Frame.Move frame target.2.val :=
  let box := neighborhood.box
  let finish : Gaussian.Basic.Canonical := ⟨box.xUpper, box.yUpper⟩
  have finishInside : box.Contains finish :=
    ⟨box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid, Fraction.Order.Basic.le_refl _⟩
  let target := Power.Frame.Realization.ofParameter (neighborhood.parameter_nonzero finishInside) degree
    (neighborhood.owner ⟨0, degree.positive⟩).degreeAtLeastTwo
  ⟨target, neighborhood.move separated finish finishInside target.2.val⟩

/-- Degree one automatically constructs a complete cubic matching across a computed local affine segment. -/
private def linear_corner_move (point : Gaussian.Basic.Canonical)
    (nonzero : linearCurve.toCurve.polynomial.eval point ≠ 0) :=
  let retained := linear_power_neighborhood point nonzero
  power_neighborhood_corner_move retained.2 (Power.Frame.ofParameter_separated nonzero _ (by decide))

/-- Degree two automatically constructs the complete cubic endpoint matching in its computed common box. -/
private def quadratic_corner_move (point : Gaussian.Basic.Canonical)
    (nonzero : quadraticCurve.toCurve.polynomial.eval point ≠ 0) :=
  let retained := quadratic_power_neighborhood point nonzero
  power_neighborhood_corner_move retained.2 (Power.Frame.ofParameter_separated nonzero _ (by decide))

/-- Degree four's local affine move retains the original complete three-root source frame. -/
private def quartic_corner_move (point : Gaussian.Basic.Canonical)
    (nonzero : quarticCurve.toCurve.polynomial.eval point ≠ 0) :=
  let retained := quartic_power_neighborhood point nonzero
  power_neighborhood_corner_move retained.2 (Power.Frame.ofParameter_separated nonzero _ (by decide))

/-- Degree five constructs the same local affine matching from its original three-root frame. -/
private def quintic_corner_move (point : Gaussian.Basic.Canonical)
    (nonzero : quinticCurve.toCurve.polynomial.eval point ≠ 0) :=
  let retained := quintic_power_neighborhood point nonzero
  power_neighborhood_corner_move retained.2 (Power.Frame.ofParameter_separated nonzero _ (by decide))

/-- The original quartic double cover shares the common coordinate budget and complete endpoint matching. -/
private def quartic_double_corner_move (point : Gaussian.Basic.Canonical)
    (nonzero : quarticDoubleCurve.polynomial.eval point ≠ 0) :=
  let retained := quartic_double_power_neighborhood point nonzero
  power_neighborhood_corner_move retained.2 (Power.Frame.ofParameter_separated nonzero _ (by decide))

/-- Degree two materializes cells from its same original three-sheet branch inverse sources. -/
@[expose]
public def quadratic_branch_grid := Neighborhoods.BranchGrid.ofNeighborhoods
  quadraticBranchNeighborhoods (by decide)

/-- Degree four's complete original branch inverse family supplies its common retained affine grid. -/
@[expose]
public def quartic_branch_grid := Neighborhoods.BranchGrid.ofNeighborhoods
  quarticBranchNeighborhoods (by decide)

/-- Degree five's other coprime residue uses the same retained branch-grid constructor. -/
@[expose]
public def quintic_branch_grid := Neighborhoods.BranchGrid.ofNeighborhoods
  quinticBranchNeighborhoods (by decide)

/-- The original genus-indexed double-cover branch family consumes the same materialized grid constructor. -/
@[expose]
public def quartic_double_branch_grid := Neighborhoods.BranchGrid.ofNeighborhoods
  quarticDoubleBranches (by decide)

/-- Degree two prepares the complete original affine grid with branch states and ordinary closed-box margins. -/
private def quadratic_branch_faces := quadratic_branch_grid.faces

/-- Degree four materializes the same shared face classifier on its original three-sheet branch grid. -/
private def quartic_branch_faces := quartic_branch_grid.faces

/-- Degree five prepares all original cell occurrences through the same finite anchor scan. -/
private def quintic_branch_faces := quintic_branch_grid.faces

/-- The genus-indexed double cover uses the same analytic face preparation with its original nominal curve. -/
private def quartic_double_branch_faces := quartic_double_branch_grid.faces

/-- Degree two retains the exact ordinary-face and branch-hole caches from its complete original grid. -/
private def quadratic_punctured_faces := Neighborhoods.BranchGrid.PuncturedFaces.ofBank quadratic_branch_grid

/-- Degree four retains its complete original branch-hole family in the same shared ordered partition. -/
private def quartic_punctured_faces := Neighborhoods.BranchGrid.PuncturedFaces.ofBank quartic_branch_grid

/-- Degree five's other coprime residue uses the same complete ordinary-face and branch-hole partition. -/
private def quintic_punctured_faces := Neighborhoods.BranchGrid.PuncturedFaces.ofBank quintic_branch_grid

/-- The genus-indexed quartic double cover constructs the same shared partition with its original branch bank. -/
private def quartic_double_punctured_faces :=
  Neighborhoods.BranchGrid.PuncturedFaces.ofBank quartic_double_branch_grid

/-- Degree two retains its computed original chart-domain certificate and shared enclosing branch bank. -/
@[expose]
public def quadratic_branch_domains := Neighborhoods.BranchGrid.Framed.ofBranchCharts quadratic_branch_grid

/-- Degree four retains one computed chart-domain certificate for all original grid and hole consumers. -/
@[expose]
public def quartic_branch_domains := Neighborhoods.BranchGrid.Framed.ofBranchCharts quartic_branch_grid

/-- Degree five shares its computed chart domains with the same actual framed bank and boundary packets. -/
@[expose]
public def quintic_branch_domains := Neighborhoods.BranchGrid.Framed.ofBranchCharts quintic_branch_grid

/-- The genus-indexed double cover retains its same original curve in one shared computed chart-domain certificate. -/
@[expose]
public def quartic_double_branch_domains :=
  Neighborhoods.BranchGrid.Framed.ofBranchCharts quartic_double_branch_grid

/-- Degree two's actual enclosing branch bank is retained by its same original chart-domain certificate. -/
@[expose]
public def quadratic_framed_grid := quadratic_branch_domains.val

/-- Degree four's actual enclosing bank is the same original retained domain-certificate payload. -/
@[expose]
public def quartic_framed_grid := quartic_branch_domains.val

/-- Degree five's hole and vertex consumers use the same original computed framed-bank payload. -/
@[expose]
public def quintic_framed_grid := quintic_branch_domains.val

/-- The original double cover's hole consumers use its same retained original framed-bank payload. -/
@[expose]
public def quartic_double_framed_grid := quartic_double_branch_domains.val

/-- Materialize the complete original power-root frame at every vertex of the same enclosing affine grid. -/
@[expose]
public def affine_grid_frames {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (domains : ChartDomains bank) (atLeastTwo : 2 ≤ sheets) :
    (domains : ChartDomains bank) ×
      Purelib.RootIsolation.Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩ :=
  ⟨domains, Purelib.RootIsolation.Power.Grid.FrameBank.ofGrid domains.val.bank.grid
    ⟨sheets, neighborhoods.sheetsPositive⟩ atLeastTwo⟩

/-- The actual affine frame pipeline's selected cells pay the computed original branch-chart allowances. -/
private theorem affine_grid_frames_power_bound {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (domains : ChartDomains bank) (atLeastTwo : 2 ≤ sheets) (index : Fin curve.polynomial.natDegree)
    {point : Gaussian.Basic.Canonical}
    (inside : (((affine_grid_frames domains atLeastTwo).1).val.bank.cell index).box.Contains point) :
    Gaussian.Norm.Basic.normSq (curve.polynomial.eval point) ≤ neighborhoods.powerAllowance index :=
  (domains.property index inside).1

/-- Every paid sheet sample on the actual affine grid lies in the original chart of its same branch occurrence. -/
private theorem affine_grid_frames_chart_contains {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (domains : ChartDomains bank) (atLeastTwo : 2 ≤ sheets) (index : Fin curve.polynomial.natDegree)
    {point parameter : Gaussian.Basic.Canonical}
    (inside : (((affine_grid_frames domains atLeastTwo).1).val.bank.cell index).box.Contains point)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
      neighborhoods.powerAllowance index) : (neighborhoods.box index).Contains parameter :=
  (domains.property index inside).2 parameter residual

/-- Degree two retains every original cubic fibre frame on its same enclosing affine grid. -/
@[expose]
public def quadratic_grid_frames := affine_grid_frames quadratic_branch_domains (by decide)

/-- Degree four materializes the same complete cubic frame bank on its original grid vertices. -/
@[expose]
public def quartic_grid_frames := affine_grid_frames quartic_branch_domains (by decide)

/-- Degree five's other coprime residue retains the same original cubic grid-fibre frames. -/
@[expose]
public def quintic_grid_frames := affine_grid_frames quintic_branch_domains (by decide)

/-- The genus-indexed quartic double cover uses the same materialized grid frame bank with two roots per vertex. -/
@[expose]
public def quartic_double_grid_frames := affine_grid_frames quartic_double_branch_domains (by decide)

/-- An original quadratic-grid cubic sheet constructs its branch overlap without supplied sample containment. -/
private def quadratic_branch_overlap (index : Fin quadraticCurve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex quadratic_grid_frames.1.val.bank.grid point)
    (inside : (quadratic_grid_frames.1.val.bank.cell index).box.Contains point) (sheet : Fin 3) (start : Nat) :=
  ChartDomains.Overlap.ofGridSheet quadratic_grid_frames.1 quadratic_grid_frames.2 index point member inside sheet start

/-- An original quartic-grid cubic sheet retains its same original branch owner in the computed overlap. -/
private def quartic_branch_overlap (index : Fin quarticCurve.polynomial.natDegree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex quartic_grid_frames.1.val.bank.grid point)
    (inside : (quartic_grid_frames.1.val.bank.cell index).box.Contains point) (sheet : Fin 3) (start : Nat) :=
  ChartDomains.Overlap.ofGridSheet quartic_grid_frames.1 quartic_grid_frames.2 index point member inside sheet start

/-- An original quintic-grid cubic sheet constructs both actual branch-image comparisons from its stored occurrence. -/
private def quintic_branch_overlap (index : Fin quinticCurve.polynomial.natDegree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex quintic_grid_frames.1.val.bank.grid point)
    (inside : (quintic_grid_frames.1.val.bank.cell index).box.Contains point) (sheet : Fin 3) (start : Nat) :=
  ChartDomains.Overlap.ofGridSheet quintic_grid_frames.1 quintic_grid_frames.2 index point member inside sheet start

/-- The genus-indexed double cover's original grid sheet uses the same overlap without changing its nominal curve. -/
private def quartic_double_branch_overlap (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex quartic_double_grid_frames.1.val.bank.grid point)
    (inside : (quartic_double_grid_frames.1.val.bank.cell index).box.Contains point) (sheet : Fin 2) (start : Nat) :=
  ChartDomains.Overlap.ofGridSheet quartic_double_grid_frames.1 quartic_double_grid_frames.2
    index point member inside sheet start

/-- Both retained overlap channels answer independent finite requests from their original cached comparisons. -/
@[expose]
public def branch_overlap_requests {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {index : Fin curve.polynomial.natDegree}
    {point : Gaussian.Basic.Canonical} {inside : (domains.val.bank.cell index).box.Contains point}
    {value : CoherentNamed} {source : GeometricApproximation} {start : Nat}
    (overlap : ChartDomains.Overlap domains index point inside value source start)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (overlap.base.compare leftStart rightStart epsilon positive,
    overlap.parameter.compare leftStart rightStart epsilon positive)

/-- An original ordinary cell constructs one root-preparation budget and finite depth from its retained clearance. -/
private def ordinary_face_budget {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (face : Neighborhoods.BranchGrid.RegularFace bank) :=
  Region.Budget.ofCell face.cell face.clearance ⟨sheets, neighborhoods.sheetsPositive⟩

/-- Degree two's ordinary cubic faces construct the same original-owner root budget without supplied radii. -/
private def quadratic_face_budget := ordinary_face_budget (bank := quadratic_framed_grid.bank)

/-- Degree four's ordinary faces compute one common cubic-root preparation and subdivision budget. -/
private def quartic_face_budget := ordinary_face_budget (bank := quartic_framed_grid.bank)

/-- Degree five's other coprime residue reuses the same automatic cleared-cell budget. -/
private def quintic_face_budget := ordinary_face_budget (bank := quintic_framed_grid.bank)

/-- The original quartic double cover uses the same cell preparation and finite-depth constructor. -/
private def quartic_double_face_budget := ordinary_face_budget (bank := quartic_double_framed_grid.bank)

/-- An original ordinary face constructs actual closed root transports above every automatically computed leaf. -/
private def ordinary_face_corners {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (face : Neighborhoods.BranchGrid.RegularFace bank) (atLeastTwo : 2 ≤ sheets) :=
  let budget := Region.Budget.ofCell face.cell face.clearance
    ⟨sheets, neighborhoods.sheetsPositive⟩
  fun (leaf : Rational.Box)
      (member : leaf ∈ Rectangle.Partition.PreparedBoxPartitions.cells budget.depth face.cell.box) =>
    Region.Budget.Corners.ofLeaf budget atLeastTwo member

/-- Degree two constructs the actual closed cubic corner circuits of its original ordinary faces. -/
private def quadratic_face_corners :=
  ordinary_face_corners (bank := quadratic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree four constructs the same finite closed three-root circuits above each computed ordinary leaf. -/
private def quartic_face_corners := ordinary_face_corners (bank := quartic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree five's other coprime residue uses the same derivative-uniqueness closure construction. -/
private def quintic_face_corners := ordinary_face_corners (bank := quintic_framed_grid.bank) (atLeastTwo := by decide)

/-- The original quartic double cover constructs its closed two-root leaf circuits through the same proof. -/
private def quartic_double_face_corners :=
  ordinary_face_corners (bank := quartic_double_framed_grid.bank) (atLeastTwo := by decide)

/-- An original ordinary face materializes its shared corner fibres and all indexed leaf faces once.

The complete leaf and sheet family reads the same retained vertex bank,
with no supplied movement, label-closing or indexed-boundary certificate.
-/
private def ordinary_indexed_faces {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (face : Neighborhoods.BranchGrid.RegularFace bank) (atLeastTwo : 2 ≤ sheets) :=
  let budget := Region.Budget.ofCell face.cell face.clearance
    ⟨sheets, neighborhoods.sheetsPositive⟩
  let vertices := Region.Budget.Vertices.ofBudget budget atLeastTwo
  let faces := vertices.faces atLeastTwo
  show (vertices : budget.Vertices) ×
    List ((leaf : {leaf : Rational.Box //
      leaf ∈ Rectangle.Partition.PreparedBoxPartitions.cells budget.depth face.cell.box}) ×
        Region.Budget.Faces vertices leaf.val leaf.property) from ⟨vertices, faces⟩

/-- Degree two's cubic faces retain one shared fibre bank and their complete indexed leaf family. -/
private def quadratic_indexed_faces :=
  ordinary_indexed_faces (bank := quadratic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree four constructs all indexed cubic leaf faces on its same materialized vertex bank. -/
private def quartic_indexed_faces :=
  ordinary_indexed_faces (bank := quartic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree five's other coprime residue constructs the same shared indexed three-sheet face family. -/
private def quintic_indexed_faces :=
  ordinary_indexed_faces (bank := quintic_framed_grid.bank) (atLeastTwo := by decide)

/-- The original quartic double cover uses the same cached vertex and indexed face constructors. -/
private def quartic_double_indexed_faces :=
  ordinary_indexed_faces (bank := quartic_double_framed_grid.bank) (atLeastTwo := by decide)

/-- An original ordinary face automatically materializes its complete oriented lifted mesh and finite incidence.

The original closed-region clearance computes the depth and all root
preparations. Positive triangle geometry and shared indexed transport
cancellation require no extra successful-check or closing certificate.
-/
@[expose]
public def ordinary_lifted_mesh {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (face : Neighborhoods.BranchGrid.RegularFace bank) (atLeastTwo : 2 ≤ sheets) :=
  let budget := Region.Budget.ofCell face.cell face.clearance
    ⟨sheets, neighborhoods.sheetsPositive⟩
  Region.Budget.Mesh.ofBudget budget atLeastTwo

/-- Degree two constructs its actual positively oriented three-sheet ordinary-cell meshes. -/
@[expose]
public def quadratic_lifted_mesh :=
  ordinary_lifted_mesh (bank := quadratic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree four constructs the complete actual cubic-root triangle bank and incidence for each ordinary cell. -/
@[expose]
public def quartic_lifted_mesh :=
  ordinary_lifted_mesh (bank := quartic_framed_grid.bank) (atLeastTwo := by decide)

/-- Degree five's other coprime residue retains the same automatic shared-corner lifted meshes. -/
@[expose]
public def quintic_lifted_mesh :=
  ordinary_lifted_mesh (bank := quintic_framed_grid.bank) (atLeastTwo := by decide)

/-- The original quartic double cover uses the same positive lifted-mesh construction and incidence algorithm. -/
@[expose]
public def quartic_double_lifted_mesh :=
  ordinary_lifted_mesh (bank := quartic_double_framed_grid.bank) (atLeastTwo := by decide)

end

end

end TestPurelib.Curves.Superelliptic.Inputs
