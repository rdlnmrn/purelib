module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Cycle
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Loop.Winding
import Purelib.Polynomial.Geometry.Grid.Boundary.Simplicity
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Divisibility
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Cycle

/-!
# Period divisibility of the actual saved exterior return

The original signed perimeter action and its supplied first-return orbit
construct one retained returned power-root lift. Its winding, read on the
same framed outer square, forces divisibility by the curve's original
infinity base power. No component action or geometric cap is substituted.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Grid.EdgeBank
open Purelib.Riemann.Paths

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.Prefixes

/-- The actual retained exterior return's original orbit has period divisible by the infinity base power.

The same saved coarse return and supplied orbit feed the original returned
lift constructor. The enclosing frame derives its polynomial winding from
its retained paid radius; the actual repeated walk and its closed root
polygon give the integer divisibility relation. Only scalar period and
remainder readbacks are transported, without a supplied winding or native
agreement premise. Component coverage and fixed cyclic order are separate.
-/
theorem period_dvd
    {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (framed : Framed original)
    {frames : Power.Grid.FrameBank framed.bank.grid curve.rootDegree}
    {edges : Power.Grid.EdgeBank frames} {faces : PuncturedFaces framed.bank}
    {cells : faces.CellMeshes edges} {refined : Refinement cells chosenDepth}
    {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
    {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
    {prepared : assembly.BoundaryPreparation sides}
    {walk : Walks.Walk framed.bank.grid
      (point framed.bank.ambient.xLower framed.bank.ambient.yLower)
      (point framed.bank.ambient.xLower framed.bank.ambient.yLower)}
    {saved : prepared.FrameSources framed.frame walk}
    {regulars : DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
    {actions : saved.Actions regulars} (table : Prefixes actions)
    {sheet : Fin sheets} (orbit : table.returned.Orbit sheet) :
    curve.infinityBasePower ∣ orbit.labels.length := by
  have positive : 0 < framed.exterior.edgeCount :=
    Nat.lt_of_lt_of_le (by decide : 0 < 4)
      (framed.frame.boundary_edgeCount_ge_four framed.bank.ambient_proper)
  let period := orbit.labels.length
  let cycle := Lift.Cycle.ofOrbit edges framed.exterior positive
    table.returned table.returned_same sheet orbit
  have periodRead : cycle.period = period :=
    Lift.Cycle.ofOrbit_period edges framed.exterior positive
      table.returned table.returned_same sheet orbit
  obtain ⟨turns, multiple⟩ :=
    cycle.samples.returned_winding_multiple cycle.returns
  have exteriorRead : PreparedPathWinding.ClearPath.rawWinding framed.exterior.path =
      (4 : Int) * (curve.polynomial.natDegree : Int) := framed.exterior_winding
  have windingRead :
      PreparedPathWinding.ClearPath.rawWinding (Walks.Walk.cons cycle.parts.edge cycle.tail).path =
        (period : Int) * (4 * (curve.polynomial.natDegree : Int)) :=
    cycle.samples.closed_base_winding.symm.trans
      ((cycle.base_winding.trans
        (congrArg (fun value : Int => (cycle.period : Int) * value) exteriorRead)).trans
          (congrArg (fun count : Nat => (count : Int) * (4 * (curve.polynomial.natDegree : Int))) periodRead))
  have scale : (period : Int) * (4 * (curve.polynomial.natDegree : Int)) =
      (sheets : Int) * (4 * turns) := windingRead.symm.trans multiple
  have leftOrder : (4 : Int) * ((period : Int) * (curve.polynomial.natDegree : Int)) =
      (period : Int) * (4 * (curve.polynomial.natDegree : Int)) :=
    (Int.Arithmetic.mul_assoc 4 (period : Int) (curve.polynomial.natDegree : Int)).symm.trans
      ((congrArg (fun value : Int => value * (curve.polynomial.natDegree : Int))
        (Int.Arithmetic.mul_comm 4 (period : Int))).trans
          (Int.Arithmetic.mul_assoc (period : Int) 4 (curve.polynomial.natDegree : Int)))
  have rightOrder : (sheets : Int) * (4 * turns) = 4 * ((sheets : Int) * turns) :=
    (Int.Arithmetic.mul_assoc (sheets : Int) 4 turns).symm.trans
      ((congrArg (fun value : Int => value * turns) (Int.Arithmetic.mul_comm (sheets : Int) 4)).trans
        (Int.Arithmetic.mul_assoc 4 (sheets : Int) turns))
  have cancelled : (period : Int) * (curve.polynomial.natDegree : Int) = (sheets : Int) * turns :=
    Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
      (leftOrder.trans (scale.trans rightOrder))
  have intDivides : (sheets : Int) ∣ ((period * curve.polynomial.natDegree : Nat) : Int) :=
    ⟨turns, (Int.natCast_mul period curve.polynomial.natDegree).trans cancelled⟩
  have natDivides : sheets ∣ period * curve.polynomial.natDegree := Int.Divisibility.to_nat intDivides
  have remainder : period * curve.polynomial.natDegree % sheets = 0 :=
    Nat.Divisibility.mod_eq_zero_of_dvd natDivides
  exact Nat.Divisibility.of_mod_eq_zero ((curve.power_degree_mod_eq_zero_iff period).mp remainder)

section CoprimeReturn

open Purelib.Data.Nat

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher} (framed : Framed original)
  {frames : Power.Grid.FrameBank framed.bank.grid curve.rootDegree}
  {edges : Power.Grid.EdgeBank frames} {faces : PuncturedFaces framed.bank}
  {cells : faces.CellMeshes edges} {refined : Refinement cells chosenDepth}
  {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides}
  {walk : Walks.Walk framed.bank.grid
    (point framed.bank.ambient.xLower framed.bank.ambient.yLower)
    (point framed.bank.ambient.xLower framed.bank.ambient.yLower)}
  {saved : prepared.FrameSources framed.frame walk}
  {regulars : DependentVector (fun row : Fin saved.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
  {actions : saved.Actions regulars} (table : Prefixes actions)

/-- Coprimality forces every original outer-return orbit to have exactly the displayed sheet count.

The original framed perimeter pays the winding divisibility internally.
Its same retained first-return orbit is positive and bounded by the sheet
count. Coprimality makes the divisor the full sheet count, so the two
bounds identify this actual orbit length without changing its labels.
-/
theorem period_eq_sheets_of_coprime
    (coprime : Coprime.Basic.CoprimeCertificate sheets curve.polynomial.natDegree)
    {sheet : Fin sheets} (orbit : table.returned.Orbit sheet) : orbit.labels.length = sheets := by
  have divisorOne : curve.ramificationDivisor = 1 :=
    coprime.eq_one_of_dvd curve.ramificationDivisor_dvd_sheets curve.ramificationDivisor_dvd_degree
  have base : curve.infinityBasePower = sheets :=
    (congrArg (fun divisor : Nat => sheets / divisor) divisorOne).trans (Division.div_one sheets)
  have divides := period_dvd (framed := framed) (table := table) orbit
  rewrite [base] at divides
  exact Nat.le_antisymm orbit.length_le (Divisibility.le_of_dvd orbit.labels_positive divides)

/-- The actual signed outer-perimeter return is a single cycle for coprime sheet count and polynomial degree.

Every original physical sheet returns after the full sheet count and has
no shorter positive return. The bijection remains the one retained by the
same original coarse perimeter prefixes, including their orientations.
-/
theorem singleCycle_of_coprime
    (coprime : Coprime.Basic.CoprimeCertificate sheets curve.polynomial.natDegree) :
    Fin.Bijection.IsSingleCycle table.returned := by
  constructor
  · intro sheet
    let orbit := Fin.Bijection.Orbit.ofPermutation table.returned sheet
    have count := period_eq_sheets_of_coprime (framed := framed) (table := table) coprime orbit
    exact (congrArg (fun steps : Nat => Fin.Bijection.iterateForward table.returned steps sheet) count).symm.trans
      orbit.returns
  · intro sheet steps positive small
    let orbit := Fin.Bijection.Orbit.ofPermutation table.returned sheet
    have count := period_eq_sheets_of_coprime (framed := framed) (table := table) coprime orbit
    exact orbit.no_early_return steps positive (small.trans_eq count.symm)

/-- Every physical sheet belongs to the same retained original outer-return orbit in the coprime case. -/
theorem orbit_complete_of_coprime
    (coprime : Coprime.Basic.CoprimeCertificate sheets curve.polynomial.natDegree)
    {sheet : Fin sheets} (orbit : table.returned.Orbit sheet) (target : Fin sheets) : target ∈ orbit.labels :=
  orbit.contains_of_singleCycle (singleCycle_of_coprime (framed := framed) (table := table) coprime) target

end CoprimeReturn

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.Prefixes

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
