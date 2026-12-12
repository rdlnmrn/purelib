module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-!
# Same retained collar geometry at the paid whole-leaf Model depth

Uniform degree/root-source payments are completed before one extension of
the original retained mesh. The same collar rows then build their actual
caps and leaf Models at that single geometry; coefficients and incident
primitive tolerances are absent from the geometry selection.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation
open Framed (ChartDomains)
open PuncturedFaces
open CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}

namespace LiftedMeshes.VertexPreparation.Collars

/-- Original degree constants and retained numerical source payments for the same saved cell bank. -/
@[expose] def ModelScalars
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩) :=
  (constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩) ×
  (ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}) ×
    prepared.cells.InverseSources curve.polynomial constants ceiling

/-- Complete the degree-only constants and actual per-cell source/radius bank once.

The defining polynomial is an actual supplied cache with its exact
original readback. No differential coefficient, geometry reconstruction,
root Coordinate, packet or primitive tolerance enters these payments.
-/
def prepareModelScalars
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (polynomial : Geometry.ClearPath.GaussianPolynomial) (polynomial_eq : polynomial = curve.polynomial) :
    ModelScalars prepared := by
  let degree : Nat.Positive.RootDegree := ⟨sheets, neighborhoods.sheetsPositive⟩
  let constants := InverseRootComparison.Power.prepareMismatchConstants degree
  let ceiling := InverseRootPolynomial.Power.threshold degree
  let sources := CellMeshes.prepareInverseSources degree prepared.cells polynomial polynomial_eq constants
    ⟨ceiling, rfl, InverseRootPolynomial.Power.threshold_positive degree⟩
  have same : polynomial = curve.polynomial := polynomial_eq
  exact ⟨constants, ⟨ceiling, rfl, InverseRootPolynomial.Power.threshold_positive degree⟩,
    Eq.mp (congrArg (fun savedPolynomial => prepared.cells.InverseSources savedPolynomial constants
      ⟨ceiling, rfl, InverseRootPolynomial.Power.threshold_positive degree⟩) same) sources⟩

namespace Refinement

/-- Extend the same original refinement at the depth that pays the retained collar and Model floors. -/
@[inline] private def forModelsAtDepth
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (extra : Nat)
    (modelBound : scalars.2.2.depth - prepared.cells.depth ≤ extra)
    (collarBound : saved.2.2.maximum (fun _hole row => row.subdivisionDepth) ≤ extra) :
    {fine : saved.Refinement // scalars.2.2.depth ≤ prepared.cells.depth + fine.1} := by
  let modelDepth := scalars.2.2.depth
  let baseDepth := prepared.cells.depth
  let depth := baseDepth + extra
  have sourceOrdered : prepared.cells.depth ≤ depth := Nat.le_add_right _ _
  let fine := prepared.refined.withDepthFloor prepared.ambient prepared.ambient_eq depth sourceOrdered
  have modelPaid : modelDepth ≤ depth := by
    rcases Nat.le_total modelDepth baseDepth with before | after
    · exact before.trans (Nat.le_add_right _ _)
    · exact (Nat.Subtraction.add_sub_of_le after).symm.trans_le
        (Nat.add_le_add_left modelBound baseDepth)
  have subdivisions : ∀ hole, (saved.2.2.get hole).subdivisionDepth ≤ extra :=
    fun hole =>
      (DependentVector.get_le_maximum (fun _hole row => row.subdivisionDepth) saved.2.2 hole).trans collarBound
  let retained : saved.Refinement :=
    ⟨extra, fine.val, fine.property.1, fine.property.2, subdivisions⟩
  exact ⟨retained, modelPaid⟩

/-- Extend the same original rows once to pay both saved collar depths and the saved whole-leaf depth maximum.

The returned value is the original Collars.Refinement, with one additional
scalar bound. Its actual mesh is produced by the original withDepthFloor
on prepared.refined, retaining old fibres, ordered side actions and every
saved packet/path association. The original refine default is untouched.
-/
def forModels (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) :
    {fine : saved.Refinement // scalars.2.2.depth ≤ prepared.cells.depth + fine.1} :=
  let collarDepth := saved.2.2.maximum (fun _hole row => row.subdivisionDepth)
  let modelExtra := scalars.2.2.depth - prepared.cells.depth
  let extra := max collarDepth modelExtra
  forModelsAtDepth prepared realized saved scalars extra
    (Nat.Order.le_max_right _ _) (Nat.Order.le_max_left _ _)

/-- Bound an additional requested depth within the same retained collar and whole-leaf refinement.

The requested minimum shares the one refinement with the original
collar depths and saved model floor. All previous coordinate fibres,
side refinements and retained collar payloads survive on that geometry.
-/
def forModelsAtLeast
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (minimum : Nat) :
    {fine : {value : saved.Refinement // scalars.2.2.depth ≤ prepared.cells.depth + value.1} //
      minimum ≤ fine.val.1} :=
  let collarDepth := saved.2.2.maximum (fun _hole row => row.subdivisionDepth)
  let modelExtra := scalars.2.2.depth - prepared.cells.depth
  let native := max collarDepth modelExtra
  let extra := max native minimum
  let upper := Nat.Order.le_max_left native minimum
  let fine := forModelsAtDepth prepared realized saved scalars extra
    ((Nat.Order.le_max_right collarDepth modelExtra).trans upper)
    ((Nat.Order.le_max_left collarDepth modelExtra).trans upper)
  ⟨fine, Nat.Order.le_max_right native minimum⟩

end Refinement

/-- The same paid ordinary refinement, original vertex realization, cap bank and shared whole-leaf Models.

All fields are existing owners or exact dependent vectors. No second
triangulation, atlas, model family or coefficient-index table is added.
-/
@[expose] def ModelGeometry (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (current modelStart : Nat) :=
  (fine : {value : saved.Refinement // scalars.2.2.depth ≤ prepared.cells.depth + value.1}) ×
  (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.val.1, fine.val.2.val⟩) ×
  (_caps : Caps saved fine.val fineRealized) ×
  (coordinates : CellMeshes.Refinement.Coordinates fine.val.2.val) ×
    CellMeshes.Refinement.Coordinates.LeafModels coordinates scalars.2.2 current modelStart

/-- Materialize the original vertex, cap, coordinate and Model banks on one held paid refinement. -/
@[inline] private def prepareModelGeometryWithRefinement
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (atLeastTwo : 2 ≤ sheets) (current modelStart : Nat)
    (fine : {value : saved.Refinement // scalars.2.2.depth ≤ prepared.cells.depth + value.1}) :
    ModelGeometry saved scalars current modelStart :=
  let refinement : (depth : Nat) × CellMeshes.Refinement prepared.cells depth :=
    ⟨prepared.cells.depth + fine.val.1, fine.val.2.val⟩
  let fineRealized := prepared.prepareVertices refinement
  let caps := prepareCaps prepared saved fine.val fineRealized atLeastTwo
  let coordinates := CellMeshes.Refinement.prepareCoordinates fine.val.2.val
  let models := CellMeshes.Refinement.Coordinates.prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
    prepared.cells (prepared.cells.depth + fine.val.1) fine.val.2.val coordinates scalars.2.2 fine.property
    current modelStart
  ⟨fine, fineRealized, caps, coordinates, models⟩

/-- Prepare the actual caps and one shared Model per final leaf/sheet on the same paid geometry.

The original saved collar bank is reused. One original row extension and
one original vertex realization precede the original cap constructor and
one original leaf-coordinate bank. Uniform source/depth values are read,
not reconstructed; incident coefficient tolerances affect only later
primitive indices on these retained values.
-/
def prepareModelGeometry
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (atLeastTwo : 2 ≤ sheets) (current modelStart : Nat) :
    ModelGeometry saved scalars current modelStart :=
  prepareModelGeometryWithRefinement prepared realized saved scalars atLeastTwo current modelStart
    (Refinement.forModels prepared realized saved scalars)

/-- Build the same selected cap and whole-leaf Model geometry at a paid additional depth.

Choose the common refinement before constructing the attached caps,
vertices and Model bank. The returned depth certificate concerns that
same retained realization.
-/
def prepareModelGeometryAtLeast
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (atLeastTwo : 2 ≤ sheets) (current modelStart minimum : Nat) :
    {geometry : ModelGeometry saved scalars current modelStart // minimum ≤ geometry.1.val.1} :=
  let paid := Refinement.forModelsAtLeast prepared realized saved scalars minimum
  let geometry := prepareModelGeometryWithRefinement prepared realized saved scalars atLeastTwo current modelStart
    paid.val
  ⟨geometry, paid.property⟩

/-- The retained whole-leaf model bank of `prepareModelGeometryAtLeast` is `prepareLeafModels`. -/
theorem prepareModelGeometryAtLeast_models
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    {squareAt : Fin prepared.faces.holes.length → Box} (saved : realized.Collars start requested squareAt)
    (scalars : ModelScalars prepared) (atLeastTwo : 2 ≤ sheets) (current modelStart minimum : Nat) :
    let out := prepareModelGeometryAtLeast prepared realized saved scalars atLeastTwo current modelStart minimum
    out.val.2.2.2.2 =
      CellMeshes.Refinement.Coordinates.prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩
        prepared.cells (prepared.cells.depth + out.val.1.val.1) out.val.1.val.2.val out.val.2.2.2.1
        scalars.2.2 out.val.1.property current modelStart := by
  rfl

/-- Prepare all retained collar, fine-cap and whole-leaf Model values without a caller-supplied depth table.

The original default ordinary realization remains the source of every
packet/path/collar. The degree/root-source bank and original saved collar
depths choose the single finer geometry internally. No differential
coefficient, primitive index, analytic contact or finer mesh is supplied.
-/
def prepareModelCollars (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested)
    (current modelStart : Nat) :
    (saved : realized.Collars start requested) ×
    (scalars : ModelScalars prepared) × ModelGeometry saved scalars current modelStart :=
  let polynomial := curve.polynomial
  let scalars := prepareModelScalars prepared polynomial rfl
  let saved := LiftedMeshes.VertexPreparation.prepareCollars domains prepared realized
    start requested positive
  let geometry := prepareModelGeometry prepared realized saved scalars atLeastTwo current modelStart
  ⟨saved, scalars, geometry⟩

end LiftedMeshes.VertexPreparation.Collars

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
