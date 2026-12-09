module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Data.Fin.Product.Code
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append

/-! # Exact spatial movement totals on the original installed component words -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_mul_right sumFin_product sumFin_succ)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Data.List

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Read the spatial contribution at one actual component's bounded signed rim occurrence. -/
@[expose] public def componentRimSpatialCharge
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (component : perimeter.Component)
    (position : Fin (perimeter.componentWord component).length) : Rational :=
  let address := perimeter.componentSourceAt component position
  fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead address.val.2

set_option cleanup.letToHave false in
/-- Every original return round contributes the same spatial charge over its saved signed fine word. -/
@[expose] public def ComponentRimSpatialChargeSum : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (component : perimeter.Component),
    sumFin (componentRimSpatialCharge sameOrdinary intervals intervalsRead perimeter component) =
      (component.2.labels.length : Rational) * 1024

set_option cleanup.letToHave false in
/-- One actual original installed orbit contributes once for each of its retained rounds. -/
public theorem sum_componentRimSpatialCharge : ComponentRimSpatialChargeSum (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter component
  let rate := fineRimSpatialCharge (attached := attached) sameOrdinary intervals intervalsRead
  let values := componentRimSpatialCharge sameOrdinary intervals intervalsRead perimeter component
  let count := attached.2.1.positions.length
  let rounds := component.2.labels.length
  have dimension : rounds * count = (perimeter.componentWord component).length :=
    (perimeter.componentWord_length component).symm
  let indexed (position : Fin (rounds * count)) := values (Fin.cast dimension position)
  have onSource (round : Fin rounds) (source : Fin count) : indexed (Fin.mkDivMod round source) = rate source := by
    let position := Fin.cast dimension (Fin.mkDivMod round source)
    let exactAddress := perimeter.componentSourceAt component position
    let origin := exactAddress.val
    have placed : origin.1.val * count + origin.2.val = position.val :=
      (perimeter.componentSourcePosition_val component origin.1 origin.2).symm.trans
        (congrArg Fin.val exactAddress.property)
    have ordinal : position.val = round.val * count + source.val :=
      congrArg (· + source.val) (Nat.mul_comm count round.val)
    have same : origin.2 = source := Fin.ext
      ((Code.mod_code origin.1.val origin.2).symm.trans
        ((congrArg (· % count) (placed.trans ordinal)).trans (Code.mod_code round.val source)))
    exact congrArg rate same
  have row (round : Fin rounds) :
      sumFin (fun source : Fin count => indexed (Fin.mkDivMod round source)) = 1024 :=
    (sumFin_congr (onSource round)).trans (sum_fineRimSpatialCharge (attached := attached)
      sameOrdinary intervals intervalsRead)
  exact (sumFin_cast dimension values).symm.trans
    ((sumFin_product rounds count indexed).trans
      ((sumFin_congr row).trans (Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant rounds 1024)))

/-- The total sizes of the same retained orbit words equal the length of their original concatenation. -/
private theorem sum_component_lengths {Alpha Beta : Type} (labels : Alpha → List Beta) :
    (components : List Alpha) →
    sumFin (fun index : Fin components.length => ((labels (components.get index)).length : Rational)) =
      ((components.flatMap labels).length : Rational)
  | [] => rfl
  | head :: tail => by
      rw [sumFin_succ]
      change ((labels head).length : Rational) +
        sumFin (fun index : Fin tail.length => ((labels (tail.get index)).length : Rational)) = _
      rw [sum_component_lengths labels tail, Flatten.flatMap_cons, Append.length_append]
      exact (Fraction.Cast.natCast_add_direct _ _).symm

set_option cleanup.letToHave false in
/-- All actual installed rim occurrences consume the radius-independent spatial charge once per original sheet.

The fixed physical frame, its certified subdivision address and every
retained return orbit are the source of the finite sum.
-/
@[expose] public def AllRimSpatialChargeSum : Prop :=
  ∀ (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter),
    sumFin (fun disk : Fin perimeter.decomposition.components.length =>
      sumFin (componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk))) = (sheets : Rational) * 1024

set_option cleanup.letToHave false in
/-- Every actual bounded signed rim position in the installed disk bank contributes exactly once. -/
public theorem sum_allRimSpatialCharge : AllRimSpatialChargeSum (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter
  let saved := perimeter.decomposition
  let count (disk : Fin saved.components.length) : Rational := (saved.components.get disk).2.labels.length
  have whole : sumFin count = (sheets : Rational) :=
    (sum_component_lengths (fun component => component.2.labels) saved.components).trans
      ((congrArg (fun labels : List (Fin sheets) => (labels.length : Rational))
        saved.labels_eq.symm).trans (congrArg (fun size : Nat => (size : Rational)) saved.labels_length))
  exact (sumFin_congr (fun disk => sum_componentRimSpatialCharge sameOrdinary intervals intervalsRead
    perimeter (saved.components.get disk))).trans
      ((sumFin_mul_right count (1024 : Rational)).trans (congrArg (· * 1024) whole))

set_option cleanup.letToHave false in
/-- The total number of observations on all actual installed original rim words. -/
@[expose] public def AllRimPositionCount : Prop :=
  ∀ (perimeter : attached.Perimeter),
    sumFin (fun disk : Fin perimeter.decomposition.components.length =>
      ((perimeter.componentWord (perimeter.decomposition.components.get disk)).length : Rational)) =
      (sheets : Rational) * (attached.2.1.positions.length : Rational)

set_option cleanup.letToHave false in
/-- The stored signed fine word contributes one observation per original sheet.

The full retained return decomposition partitions the original sheets.
Each original cyclic word has one complete signed fine round at every
position of its stored return orbit.
-/
public theorem sum_allRimPositionCount : AllRimPositionCount (attached := attached) := by
  intro perimeter
  let saved := perimeter.decomposition
  let width := attached.2.1.positions.length
  let labels (disk : Fin saved.components.length) : Rational := (saved.components.get disk).2.labels.length
  have total : sumFin labels = (sheets : Rational) :=
    (sum_component_lengths (fun component => component.2.labels) saved.components).trans
      ((congrArg (fun names : List (Fin sheets) => (names.length : Rational))
        saved.labels_eq.symm).trans (congrArg (fun size : Nat => (size : Rational)) saved.labels_length))
  have counted (disk : Fin saved.components.length) :
      ((perimeter.componentWord (saved.components.get disk)).length : Rational) =
        labels disk * (width : Rational) :=
    (congrArg (fun size : Nat => (size : Rational))
      (perimeter.componentWord_length (saved.components.get disk))).trans
        (Fraction.Cast.natCast_mul_direct _ _)
  exact (sumFin_congr counted).trans
    ((sumFin_mul_right labels (width : Rational)).trans (congrArg (· * (width : Rational)) total))

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
