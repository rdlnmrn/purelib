module

import Purelib.Roots.Power.Frame.Preparation.Budget
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Roots.Power.MeshCoords.InverseModel.Leaf
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Roots

/-!
# Uniform source payments and one reciprocal Model per retained ordinary leaf

The saved cell bank supplies each original budget and clearance. Uniform
source and depth data precede the final actual mesh; that mesh's original
leaf-coordinate banks then supply one shared Model for both triangle
halves and every side on the same leaf and sheet.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

namespace PuncturedFaces.CellMeshes

/-- One original cell's saved comparison-floor Budget and uniform inverse-source depth payment. -/
@[expose] def InverseSourceAt (cells : faces.CellMeshes edges)
    (savedPolynomial : Geometry.ClearPath.GaussianPolynomial)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (cell : Fin faces.regulars.length) : Type :=
  (base : {value : Region.Budget (faces.regularAt cell).cell (faces.regularAt cell).clearance degree //
    value = (cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor}) ×
  (source : InverseSource base.val savedPolynomial (faces.regularAt cell).cell.box
    (faces.regularAt cell).clearance.bound base.val.data.upper) ×
    InverseSource.InverseRadius source constants ceiling

/-- Each actual cell's retained source tuple and the saved maximum full-leaf depth.

The dependent vector keeps the original bounded cell index. Each entry is
an exact tuple of original Budget, InverseSource and InverseRadius values.
Its common maximum is computed only after the source bank exists.
-/
@[expose] def InverseSources (cells : faces.CellMeshes edges)
    (savedPolynomial : Geometry.ClearPath.GaussianPolynomial)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}) :=
  (entries : DependentVector (InverseSourceAt cells savedPolynomial constants ceiling)) ×
    {depth : Nat // depth = entries.maximum (fun _entry saved => saved.2.2.selection.stage)}

/-- Prepare one uniform source/radius per original cell and retain their maximum before any final mesh is refined.

The actual degree, saved defining polynomial and fixed mismatch/threshold
values are supplied. Each original comparison-floor budget is saved once;
no old mesh, fibre, move bank, face or inverse-coordinate bank is prepared.
-/
def prepareInverseSources (actualDegree : Nat.Positive.RootDegree)
    {frames : Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Power.Grid.EdgeBank frames} (cells : faces.CellMeshes edges)
    (savedPolynomial : Geometry.ClearPath.GaussianPolynomial) (polynomial_eq : savedPolynomial = curve.polynomial)
    (constants : InverseRootComparison.Power.MismatchConstants actualDegree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}) :
    InverseSources cells savedPolynomial constants ceiling :=
  let count := faces.regulars.length
  let entries : DependentVector (InverseSourceAt cells savedPolynomial constants ceiling) :=
    DependentVector.ofFn (size := count) fun cell =>
      let original := cells.get cell
      let base := original.budget.withDepthFloor original.comparison.floor
      let box := (faces.regularAt cell).cell.box
      let lower := (faces.regularAt cell).clearance.bound
      let upper := base.data.upper
      let source := Region.Budget.prepareInverseSource base savedPolynomial polynomial_eq box rfl lower upper rfl rfl
      let paid := InverseSource.prepareRadius actualDegree base box source constants ceiling
      ⟨⟨base, rfl⟩, source, paid⟩
  let depth := entries.maximum (fun _entry saved => saved.2.2.selection.stage)
  ⟨entries, depth, rfl⟩

namespace InverseSources

/-- Read the same saved cell's original numerical source tuple. -/
@[expose] def get {cells : faces.CellMeshes edges}
    (sources : InverseSources cells savedPolynomial constants ceiling) (cell : Fin faces.regulars.length) :=
  sources.1.get cell

/-- Read the already folded maximum full-leaf depth payment. -/
@[expose] def depth {cells : faces.CellMeshes edges}
    (sources : InverseSources cells savedPolynomial constants ceiling) : Nat := sources.2.val

/-- The saved source depth is exactly the maximum of the actual retained original selections. -/
theorem depth_eq {cells : faces.CellMeshes edges}
    (sources : InverseSources cells savedPolynomial constants ceiling) :
    sources.depth = sources.1.maximum (fun _entry saved => saved.2.2.selection.stage) := sources.2.property

/-- Every original cell's actual full-leaf selection is paid by the saved common depth. -/
theorem selection_le_depth {cells : faces.CellMeshes edges}
    (sources : InverseSources cells savedPolynomial constants ceiling) (cell : Fin faces.regulars.length) :
    (sources.get cell).2.2.selection.stage ≤ sources.depth :=
  (DependentVector.get_le_maximum (fun _entry saved => saved.2.2.selection.stage) sources.1 cell).trans_eq
    sources.depth_eq.symm

end InverseSources

namespace Refinement.Coordinates

open Mesh.Coordinates (QueryAt)

/-- The original per-cell and per-leaf dependent banks of shared whole-leaf Models.

The entries retain the same actual final coordinate bank. Each saved Model
has its original first-half anchor query and the uniform radius readback;
its original domain covers both halves and all closed leaf sides.
-/
@[expose] def LeafModels {cells : faces.CellMeshes edges} {chosenDepth : Nat}
    {refined : Refinement cells chosenDepth} (coordinates : Refinement.Coordinates refined)
    (sources : InverseSources cells savedPolynomial constants ceiling) (current start : Nat) :=
  DependentVector fun cell : Fin faces.regulars.length =>
    QueryAt.LeafModels (coordinates.get cell) (sources.get cell).2.2 current start

/-- Prepare one original shared Model at every actual final leaf and sheet.

The final meshes and their inverse banks are supplied saved values. The
actual final Budget is bound once per cell. Its scalar identity to the
saved source budget changes no mesh, fibre or move-bank owner. The common
depth payment is checked against the saved maximum before construction.
-/
def prepareLeafModels (actualDegree : Nat.Positive.RootDegree)
    {frames : Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Power.Grid.EdgeBank frames}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    (cells : faces.CellMeshes edges)
    (chosenDepth : Nat) (refined : Refinement cells chosenDepth)
    (coordinates : Refinement.Coordinates refined)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (ordered : sources.depth ≤ chosenDepth) (current start : Nat) : LeafModels coordinates sources current start :=
  let count := faces.regulars.length
  DependentVector.ofFn (size := count) fun cell =>
    let saved := sources.get cell
    let original := cells.get cell
    let fineBudget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
    let fineMesh := refined.mesh cell
    let inverse := coordinates.get cell
    have budget_eq : fineBudget = saved.1.val.withDepthFloor chosenDepth :=
      congrArg (fun value => value.withDepthFloor chosenDepth) saved.1.property.symm
    have later : saved.2.2.selection.stage ≤ chosenDepth := (sources.selection_le_depth cell).trans ordered
    have baseOrdered : saved.1.val.depth ≤ chosenDepth := saved.2.2.selection.lower.trans later
    QueryAt.prepareLeaves actualDegree saved.1.val chosenDepth baseOrdered fineBudget budget_eq
      fineMesh inverse saved.2.1 constants ceiling saved.2.2 current start

set_option cleanup.letToHave false in
/-- Every actual reanchored model keeps its own original cell's ambient and numerical half-clearance. -/
theorem prepareLeafModels_source_bounds (actualDegree : Nat.Positive.RootDegree)
    {frames : Power.Grid.FrameBank bank.grid actualDegree} {edges : Power.Grid.EdgeBank frames}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    (cells : faces.CellMeshes edges) (chosenDepth : Nat) (refined : Refinement cells chosenDepth)
    (coordinates : Refinement.Coordinates refined) (sources : InverseSources cells savedPolynomial constants ceiling)
    (ordered : sources.depth ≤ chosenDepth) (current start : Nat) (cell : Fin faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (sheet : Fin actualDegree.value) :
    let models := prepareLeafModels actualDegree cells chosenDepth refined coordinates sources ordered current start
    let model := (((models.get cell).get leaf).get sheet).2.val
    model.source.1.val = (sources.get cell).2.1.ambient ∧
      model.region.bound = (faces.regularAt cell).clearance.bound / 2 := by
  let make (index : Fin faces.regulars.length) :
      QueryAt.LeafModels (coordinates.get index) (sources.get index).2.2 current start :=
    QueryAt.prepareLeaves actualDegree (sources.get index).1.val chosenDepth
      (((sources.get index).2.2.selection.lower.trans (sources.selection_le_depth index)).trans ordered)
      _ (congrArg (fun value => value.withDepthFloor chosenDepth) (sources.get index).1.property.symm)
      (refined.mesh index) (coordinates.get index) (sources.get index).2.1 constants ceiling
      (sources.get index).2.2 current start
  let models := prepareLeafModels actualDegree cells chosenDepth refined coordinates sources ordered current start
  have cellRead : models.get cell = make cell := DependentVector.ofFn_get make cell
  let read
      (retained : QueryAt.LeafModels (coordinates.get cell) (sources.get cell).2.2 current start) :=
    let model := ((retained.get leaf).get sheet).2.val
    model.source.1.val = (sources.get cell).2.1.ambient ∧
      model.region.bound = (faces.regularAt cell).clearance.bound / 2
  let base := (sources.get cell).1.val
  let fineBudget := (cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor
    |>.withDepthFloor chosenDepth
  have depthOrdered : base.depth ≤ chosenDepth :=
    ((sources.get cell).2.2.selection.lower.trans (sources.selection_le_depth cell)).trans ordered
  have budgetRead : fineBudget = base.withDepthFloor chosenDepth :=
    congrArg (fun value => value.withDepthFloor chosenDepth) (sources.get cell).1.property.symm
  have cached := QueryAt.prepareLeaves_source_bounds (polynomial := curve.polynomial)
    (baseAmbient := bank.ambient) (cell := (faces.regularAt cell).cell)
    (clearance := (faces.regularAt cell).clearance)
    (savedPolynomial := savedPolynomial) (box := (faces.regularAt cell).cell.box)
    (lower := (faces.regularAt cell).clearance.bound) (upper := base.data.upper)
    actualDegree base chosenDepth depthOrdered fineBudget budgetRead (refined.mesh cell) (coordinates.get cell)
    (sources.get cell).2.1 constants ceiling (sources.get cell).2.2 current start leaf sheet
  have original : read (make cell) := cached
  exact (congrArg read cellRead).mpr original

end Refinement.Coordinates

end PuncturedFaces.CellMeshes

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
