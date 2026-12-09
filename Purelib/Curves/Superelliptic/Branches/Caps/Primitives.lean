module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Charts.Branch.Cap

/-! # Mixed primitive bank of the original retained branch caps -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {counts : InnerCounts saved} {hole : Fin prepared.faces.holes.length}
  {coefficients : GaussianVector curve.differentialDimension}

/-- The original cap row's branch model and the primitive on its own overlap box.

The complete differential rows use the same center coordinate that
indexes the cap's overlap preparation. The primitive is indexed by the
stored model and the actual cap box at that requested stage.
-/
@[expose] def BranchPrimitive (_cap : CapRow saved fine fineRealized counts hole)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : Type :=
  let overlaps := (saved.2.2.get hole).overlaps
  (model : rows.BranchPolynomial overlaps.cap.center.coordinate stage) ×
    DensePrimitive model.polynomial overlaps.cap.box

namespace BranchPrimitive

variable {cap : CapRow saved fine fineRealized counts hole}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- Read the actual branch model retained at the original center and stage. -/
@[expose] def model (entry : BranchPrimitive cap rows stage) :
    rows.BranchPolynomial (saved.2.2.get hole).overlaps.cap.center.coordinate stage :=
  entry.1

/-- Read the already materialized primitive of that same model on the original cap box. -/
@[expose] def primitive (entry : BranchPrimitive cap rows stage) :
    DensePrimitive entry.model.polynomial (saved.2.2.get hole).overlaps.cap.box :=
  entry.2

end BranchPrimitive

/-- One mixed primitive for each original cap at a common finite sample stage.

The bounded hole selects the same original cap and branch center.
Each retained entry is shared by every face of that cap.
-/
@[expose] def BranchPrimitives (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : Type 1 :=
  DependentVector fun hole => BranchPrimitive (caps.get hole) rows stage

/-- Materialize the branch model and primitive of every original cap once.

The original stored collar spine supplies each overlap directly. Every
entry uses all supplied differential rows and the requested center stage,
then materializes the resulting polynomial's primitive on that cap's box.
-/
def prepareBranchPrimitives (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : BranchPrimitives caps rows stage :=
  saved.2.2.mapValues
    (target := fun _ row =>
      (model : rows.BranchPolynomial row.overlaps.cap.center.coordinate stage) ×
        DensePrimitive model.polynomial row.overlaps.cap.box)
    fun _ row =>
      let overlap := row.overlaps
      let model := rows.prepareBranchPolynomial overlap.cap.center.coordinate stage
      ⟨model, model.primitive overlap.cap.box⟩

namespace BranchPrimitives

variable {caps : Caps saved fine fineRealized}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- Read the already stored model and primitive at the original cap index. -/
@[expose] def get (bank : BranchPrimitives caps rows stage) (hole : Fin prepared.faces.holes.length) :
    BranchPrimitive (caps.get hole) rows stage :=
  DependentVector.get bank hole

/-- A retained entry is the complete branch producer result at its original saved cap row.

The same stage, center and box are used by both fields. The dependent
vector identity follows the original stored collar rather than preparing
a second model to supply the executable getter.
-/
theorem prepare_get (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (stage : Nat)
    (hole : Fin prepared.faces.holes.length) :
    let overlap := (saved.2.2.get hole).overlaps
    let model := rows.prepareBranchPolynomial overlap.cap.center.coordinate stage
    (prepareBranchPrimitives caps rows stage).get hole =
      (⟨model, model.primitive overlap.cap.box⟩ : BranchPrimitive (caps.get hole) rows stage) := by
  unfold get prepareBranchPrimitives
  exact DependentVector.mapValues_get _ _ hole

end BranchPrimitives
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
