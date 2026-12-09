module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Observation
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlope.Readback
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Rows
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.CutRelative.BranchReserve
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapUniformAnnular
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapUniformInner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Sum
import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Depth-independent uniform cap energy reserves for normalized directions

Combines the uniform annular and inner-filling signed energy bounds into
depth-independent cap reserves across all normalized differential directions.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Data Purelib.Data.Rat.Fraction.Order
  Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps fixedSlope_radius_bound)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar (annularEnergyScale)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
  (branchEnergyReserve closedEnergyReserve)

/-- Scalar split of the whole-cap energy charge into annular and quadratic inner charges. -/
private theorem uniform_charge_split (slope step coefficient : Rational) (count : Nat) :
    let inner := (3 / 4 : Rational) * (2 * coefficient + 4)
    let mixed := (40 * coefficient + 40) * step
    let perimeter := (count : Rational) * (coefficient + 1 + inner)
    show Prop from -(slope * step * annularEnergyScale coefficient count) =
      -(slope * mixed * perimeter) + -(2 * slope * ((count : Rational) * (inner ^ 2 * step))) := by
  intro inner mixed perimeter
  unfold annularEnergyScale
  dsimp only [mixed, perimeter]
  ring1

set_option cleanup.letToHave false in
/-- Every fixed-slope cap row obeys its `uniformCapSlope` energy charge uniformly in `c` and `depth`. -/
private theorem cap_energy_lower_of_uniformCapSlope {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {reserve : Fin curve.polynomial.natDegree → Rational}
    (saved : EnergyCollars realized frame.paidAt start requested (uniformCapSlope frame) reserve)
    {fine : saved.val.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved.val fine fineRealized)
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage)
    (hole : Fin prepared.faces.holes.length) :
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let collarRow := saved.val.2.2.get hole
    let entry := tables.get hole
    show Prop from -(collarRow.energyCharge (uniformCapSlope frame branch)) ≤
      sumFin (fun face => cornerEnergy (entry.2.values.get face)) := by
  intro branch collarRow entry
  let support := (frame.get branch).support
  let box := support.cap.box
  let G := collarRow.geometry
  let cap := caps.get hole
  let bank := tables.1.get hole
  let localAnnular := annular.1.get hole
  let slope := uniformCapSlope frame branch
  have slopeNonneg : 0 ≤ slope := uniformCapSlope_nonnegative frame branch
  have lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (entry.2.primitive.value.eval a - entry.2.primitive.value.eval b) ≤ slope * normSq (a - b) := by
    intro a b ha hb
    let canon := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * depth) depth) box
    have hSame : entry.2.primitive.value.eval a - entry.2.primitive.value.eval b =
        canon.value.eval a - canon.value.eval b :=
      (densePrimitive_increment_eq_antiderivative entry.2.primitive hb ha).trans
        (densePrimitive_increment_eq_antiderivative canon hb ha).symm
    exact (congrArg normSq hSame).trans_le
      (fixedSlope_increment_le_uniformCapSlope frame branch bounded rows depth hb ha)
  have radiusBound := fixedSlope_radius_bound saved hole
  have contains := collarRow.overlaps.cap.strict_support_of_twice_radius_le support.cap radiusBound
  have paidStage := (annular.cap_stage_le hole).trans later
  let polyEnergy (face : Fin cap.triangles.length) :=
    FaceQuery.CornerBank.polynomialCornerEnergy G cap bank entry.2.primitive.value sampleStage face
  have annularPaid := annular_energy_lower_of_lipschitz G cap bank entry.2.primitive.value
    contains.1 contains.2 slopeNonneg lipschitz
    (fun r f => (localAnnular.1.get r).1.get f) sampleStage
    (fun r f => (localAnnular.2.property.2 r f).trans paidStage)
  have innerPaid := inner_energy_lower_of_lipschitz G cap bank entry.2.primitive
    contains.1 contains.2 slopeNonneg lipschitz sampleStage
  have wholePoly : -(collarRow.energyCharge slope) ≤ sumFin polyEnergy := by
    let coeff := G.localPreparation.balanced.1.val
    let step := (1 / 2 : Rational) ^ G.retainedPath.sampling.depth
    let count := (collarRow.packet.2.edges.length : Rational)
    calc
      -(collarRow.energyCharge slope)
        = -(slope * G.mixedSecantScale * (count * (coeff + 1 + G.innerSecantCoefficient))) +
          -(2 * slope * (count * (G.innerSecantCoefficient ^ 2 * step))) :=
          uniform_charge_split slope step coeff collarRow.packet.2.edges.length
      _ ≤ _ := Arithmetic.add_le_add_direct annularPaid innerPaid
      _ = sumFin polyEnergy := (cap.sumFin_faces polyEnergy).symm
  exact wholePoly.trans_eq (sumFin_congr fun face => (tables.corner_energy_eq_polynomial hole face).symm)

set_option cleanup.letToHave false in
/-- Every normalized fixed-slope cap table pays the closed-surface branch reserve uniformly in `c` and `depth`. -/
public theorem cap_reserves_paid_of_uniformCapSlope {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested ordinaryFloor : Rational}
    (positive : 0 < ordinaryFloor)
    (saved : EnergyCollars realized frame.paidAt start requested (uniformCapSlope frame)
      (branchEnergyReserve ordinaryFloor curve.polynomial.natDegree))
    {fine : saved.val.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved.val fine fineRealized)
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage) :
    let loss (row : Fin caps.counts.count) :=
      branchEnergyReserve ordinaryFloor curve.polynomial.natDegree
        (prepared.faces.holes[(Fin.cast caps.counts.count_eq row).val]'
          (Fin.cast caps.counts.count_eq row).isLt).index
    tables.primitiveTables.RowsPaid loss ∧ sumFin loss < closedEnergyReserve ordinaryFloor := by
  intro loss
  refine ⟨fun row => ?_, caps.reserved_rows_sum_lt_closedEnergyReserve positive⟩
  let hole := Fin.cast caps.counts.count_eq row
  have capPaid := cap_energy_lower_of_uniformCapSlope frame saved caps bounded tables annular later hole
  have reserved : -loss row ≤ -((saved.val.2.2.get hole).energyCharge
      (uniformCapSlope frame (prepared.faces.holes[hole.val]'hole.isLt).index)) :=
    Arithmetic.neg_le_neg_direct (saved.property hole).2.le
  have read (face : Fin (rowTriangles fineRealized caps row).length) :
      cornerEnergy (tables.primitiveTables.get row face) =
        cornerEnergy ((tables.get hole).2.values.get face) :=
    congrArg cornerEnergy (tables.primitiveTables_get row face)
  exact (reserved.trans capPaid).trans_eq (sumFin_congr read).symm

end Purelib.Curves.Superelliptic.Periods.HigherDegree
