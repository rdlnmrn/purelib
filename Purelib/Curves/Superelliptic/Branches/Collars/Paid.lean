module

public import Purelib.Curves.Superelliptic.Branches.Collars
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.CapPayments
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Vector.Dependent

/-! # Collar preparation using the original selected branch caps -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- Prepare the original collar bank with each hole's exact selected paid cap.

The original neighbor bank and occurrence boundaries determine every
collar row. Each row uses that hole's actual residual payment on the
selected cap, and keeps the cap identity through its original packet
and balanced geometry.
-/
public def prepareCollarsAtCaps (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (start : Nat) (requested : Rational) (positive : 0 < requested) :
    let branch := fun (hole : Fin prepared.faces.holes.length) => (prepared.faces.holes[hole.val]'hole.isLt).index
    let squareAt := fun hole => (paid (branch hole)).cap.box
    { saved : realized.Collars start requested squareAt //
      ∀ hole, (saved.2.2.get hole).overlaps.cap = (paid (branch hole)).cap } := by
  intro branch squareAt
  let neighbors := domains.val.holeNeighbors prepared.faces
  let boundaries := Exteriors.HoleBoundaries.ofNeighbors realized.sewn.1 neighbors
  let count := prepared.faces.holes.length
  let prepare := fun hole : Fin count =>
    Exteriors.HoleBoundary.prepareCollarAtCap domains prepared.faces prepared.cells prepared.refined
      (boundaries.get hole) realized.identified start requested positive (paid (branch hole))
  let read := fun hole => (prepare hole).val
  let rows : boundaries.Collars realized.identified start requested squareAt := DependentVector.ofFn read
  have selected : ∀ hole, (rows.get hole).overlaps.cap = (paid (branch hole)).cap := fun hole =>
    (congrArg (fun row => row.overlaps.cap) (DependentVector.ofFn_get read hole)).trans (prepare hole).property
  exact ⟨⟨neighbors, boundaries, rows⟩, selected⟩

/-- Materialize each dependent prepared entry once with its predicate at the original bounded lookup. -/
private def ofFn_paid {size : Nat} {family : Fin size → Type u}
    (property : (index : Fin size) → family index → Prop)
    (choose : (index : Fin size) → { value : family index // property index value }) :
    {rows : DependentVector family // ∀ index, property index (rows.get index)} :=
  ⟨DependentVector.ofFn (fun index => (choose index).val), fun index =>
    (DependentVector.ofFn_get (fun index => (choose index).val) index).symm ▸ (choose index).property⟩

/-- The original selected collar bank with a strict payment at each original hole depth. -/
@[expose] public def EnergyCollars
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    (realized : prepared.VertexPreparation)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (start : Nat) (requested : Rational) (slope reserve : Fin curve.polynomial.natDegree → Rational) : Type 3 :=
  let branch := fun (hole : Fin prepared.faces.holes.length) => (prepared.faces.holes[hole.val]'hole.isLt).index
  let squareAt := fun hole => (paid (branch hole)).cap.box
  {saved : realized.Collars start requested squareAt //
    ∀ hole, let row := saved.2.2.get hole
      row.overlaps.cap = (paid (branch hole)).cap ∧ row.energyCharge (slope (branch hole)) < reserve (branch hole)}

set_option cleanup.letToHave false in
/-- Prepare the same selected cap bank with one signed reserve per original branch.

Every hole pays at its own retained collar depth. The scalar inputs
precede refinement; the resulting rows have the same original bank
indices and selected physical cap identities.
-/
public def prepareCollarsAtCapsForEnergy (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (start : Nat) (requested : Rational) (positive : 0 < requested)
    (slope reserve : Fin curve.polynomial.natDegree → Rational)
    (slopeNonnegative : ∀ branch, 0 ≤ slope branch) (reservePositive : ∀ branch, 0 < reserve branch) :
    EnergyCollars realized paid start requested slope reserve := by
  let branch := fun (hole : Fin prepared.faces.holes.length) => (prepared.faces.holes[hole.val]'hole.isLt).index
  let squareAt := fun hole => (paid (branch hole)).cap.box
  let neighbors := domains.val.holeNeighbors prepared.faces
  let boundaries := Exteriors.HoleBoundaries.ofNeighbors realized.sewn.1 neighbors
  let family (hole : Fin prepared.faces.holes.length) :=
    (boundaries.get hole).CollarPreparation realized.identified start requested (squareAt hole)
  let property (hole : Fin prepared.faces.holes.length) (row : family hole) :=
    row.overlaps.cap = (paid (branch hole)).cap ∧ row.energyCharge (slope (branch hole)) < reserve (branch hole)
  let choose (hole : Fin prepared.faces.holes.length) : {row : family hole // property hole row} :=
    Exteriors.HoleBoundary.prepareCollarAtCapForEnergy domains prepared.faces prepared.cells prepared.refined
      (boundaries.get hole) realized.identified start requested positive (paid (branch hole))
      (slope (branch hole)) (reserve (branch hole)) (slopeNonnegative (branch hole)) (reservePositive (branch hole))
  let rows := ofFn_paid property choose
  exact ⟨⟨neighbors, boundaries, rows.val⟩, rows.property⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation
