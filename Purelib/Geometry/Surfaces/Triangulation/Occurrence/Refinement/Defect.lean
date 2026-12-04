module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Defect
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Realization

/-! # Common parameters for occurrence refinement

Each target chart inherits its original face's positive parameter map through
the exact Gram form equality. -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (childCount child childSide childSide_child parentCorner parentCorner_child triangulation incoming outgoing
    vertex orderVector orderVector_apply orders_vertex oldVertexOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- The target face uses its decoded original face's actual parameter map. -/
@[expose] def parameterAt
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (index : Fin (childCount owner)) :
    Pair.ParameterMap Rational (targetInputs owner inputs index).form.determinant parameter :=
  Pair.ParameterMap.castSource (congrArg (fun form => form.determinant) (targetInput_form inputs index)).symm
    (maps.get (parentCorner index).face)

/-- Each target map retains the factor of its decoded original face. -/
theorem parameterAt_factor
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (index : Fin (childCount owner)) :
    (parameterAt maps index).factor = (maps.get (parentCorner index).face).factor :=
  Pair.ParameterMap.castSource_factor _ _

/-- Assemble target maps using the original bounded face indices and positive factors.

The ordinary realization is built from the supplied incidence, matching and
saved local subdivisions; each target entry uses its actual inherited form. -/
@[expose] def commonParameter (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) :
    CommonParameter (realization incidence orders links original saved).bank parameter :=
  let entries := parameterAt maps
  let targetMaps := DependentVector.ofFn entries
  CommonParameter.ofMaps positive targetMaps (fun index => by
    rewrite [DependentVector.ofFn_get, parameterAt_factor]
    exact factorPositive (parentCorner index).face)

/-- The target common parameter reads the original factor at the decoded parent. -/
theorem commonParameter_factor (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (index : Fin (childCount owner)) :
    (((commonParameter incidence orders links original saved positive maps factorPositive).maps.get index).factor) =
      (maps.get (parentCorner index).face).factor := by
  unfold commonParameter CommonParameter.ofMaps
  rewrite [DependentVector.ofFn_get]
  exact parameterAt_factor maps index

/-- The target corner reads its retained split through the original parent's positive map. -/
theorem target_corner_saved (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (index : Fin (childCount owner)) (position : Fin 3) :
    Occurrence.corner (realization incidence orders links original saved).bank positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
      ⟨index, position⟩ =
    Lifted.transport (maps.get (parentCorner index).face) (factorPositive (parentCorner index).face) positive
      (((saved.get (parentCorner index).face).split (parentCorner index).position).cornerTurn
        (childSide index) position) := by
  let value := (saved.get (parentCorner index).face).split (parentCorner index).position
  let retained : Face (triangulation incidence) index (targetData owner inputs index) :=
    Face.ofCaches (original.bank.get (parentCorner index).face).positive (value.oriented (childSide index))
      (value.triangle (childSide index)) (value.directions (childSide index))
      (value.directions_readback (childSide index)) (value.quadrances (childSide index))
      (value.quadrance_eq (childSide index))
  have bridge := Face.castData_transport_corner
    (vectorOfFn_apply (targetData owner inputs) index).symm retained
    (maps.get (parentCorner index).face) (factorPositive (parentCorner index).face) positive position
  let common := commonParameter incidence orders links original saved positive maps factorPositive
  have selectedPositive : 0 < (parameterAt maps index).factor := by
    rewrite [parameterAt_factor]
    exact factorPositive (parentCorner index).face
  have mapEq : common.maps.get index = parameterAt maps index := by
    unfold common commonParameter CommonParameter.ofMaps
    exact DependentVector.ofFn_get _ index
  have selected := Lifted.transport_eq_of_map_eq (common.maps.get index) (parameterAt maps index)
    (common.factor_positive index) selectedPositive positive
    (((realization incidence orders links original saved).bank.get index).cornerTurn position) mapEq
  change Lifted.transport (common.maps.get index) _ positive _ = _
  apply selected.trans
  rewrite [realization_bank_eq]
  change Lifted.transport _ _ _ ((targetBank incidence original.bank saved).get index |>.cornerTurn position) = _
  unfold targetBank
  rewrite [FaceBank.ofFaces_get]
  change Lifted.transport _ _ _ ((Face.castData _ retained).cornerTurn position) = _
  apply bridge.trans
  unfold Face.cornerTurn Face.EdgeSplit.cornerTurn
  change Lifted.transport _ _ _ (Lifted.positiveTurn _ (value.directions (childSide index) position)) = _
  rewrite [value.directions_readback]
  rfl

/-- An encoded child reads the cached split through its original corner's positive map. -/
theorem child_corner_saved (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (corner : Corner owner) (side : Fin 2) (position : Fin 3) :
    Occurrence.corner (realization incidence orders links original saved).bank positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
      ⟨child corner side, position⟩ =
    Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive
      (((saved.get corner.face).split corner.position).cornerTurn side position) := by
  apply eq_of_heq
  apply HEq.trans (heq_of_eq (target_corner_saved incidence orders links original saved positive maps
    factorPositive (child corner side) position))
  rewrite [parentCorner_child, childSide_child]
  rfl

/-- An encoded child transports the ordinary realization's actual full lifted corner. -/
theorem child_corner_transport (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (corner : Corner owner) (side : Fin 2) (position : Fin 3) :
    Occurrence.corner (realization incidence orders links original saved).bank positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
      ⟨child corner side, position⟩ =
    Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive
      (realizationChildCornerTurn incidence orders links original saved corner side position) := by
  rewrite (config := {transparency := .default}) [realizationChildCornerTurn_eq, childCornerTurn_saved]
  exact child_corner_saved incidence orders links original saved positive maps factorPositive corner side position

/-- The actual outgoing and incoming target corners compose to the transported original lift. -/
theorem corner_split_common (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (corner : Corner owner) :
    Lifted.compose
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
        (outgoing incidence corner))
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
        (incoming incidence corner)) =
    Occurrence.corner original.bank positive maps factorPositive corner := by
  change Lifted.compose
    (Occurrence.corner _ _ _ _ ⟨child corner 0, 0⟩)
    (Occurrence.corner _ _ _ _ ⟨child corner.previous 1, 1⟩) = _
  rewrite [child_corner_transport, child_corner_transport]
  unfold Occurrence.corner
  change Lifted.compose
    (Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive
      (realizationChildCornerTurn incidence orders links original saved corner 0 0))
    (Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive
      (realizationChildCornerTurn incidence orders links original saved corner.previous 1 1)) = _
  exact (Lifted.transport_compose (maps.get corner.face) (factorPositive corner.face) positive _ _).symm.trans
    (congrArg (Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive)
      (realization_corner_split incidence orders links original saved corner))

/-- Refinement preserves the full lifted contribution at each actual original vertex.

The target order is the ordinary manifold's stored expansion of the supplied
original order. Its incoming and outgoing occurrences consume the same saved
local splits and original positive face maps. -/
theorem vertexContribution_old (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (index : Fin vertexCount) :
    Occurrence.vertexContribution (realization incidence orders links original saved).bank
      (orderVector incidence orders (vertex owner index)) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive =
    Occurrence.vertexContribution original.bank (orders index) positive maps factorPositive := by
  let target := Occurrence.corner (realization incidence orders links original saved).bank positive
    (commonParameter incidence orders links original saved positive maps factorPositive).maps
    (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  let source := Occurrence.corner original.bank positive maps factorPositive
  have sums : Lifted.sum positive target
      ((orders index).corners.flatMap fun corner => [incoming incidence corner, outgoing incidence corner]) =
      Lifted.sum positive source (orders index).corners := by
    rewrite [Lifted.sum_flatMap]
    apply Lifted.sum_congr
    intro corner _
    change Lifted.compose (target (incoming incidence corner))
      (Lifted.compose (target (outgoing incidence corner)) (Lifted.zero positive)) = source corner
    rewrite [Lifted.compose_zero, Lifted.compose_comm]
    exact corner_split_common incidence orders links original saved positive maps factorPositive corner
  unfold Occurrence.vertexContribution
  rewrite [orderVector_apply, orders_vertex]
  change Lifted.compose (if (orders index).closed then Lifted.fullTurn positive else Lifted.halfTurn positive)
    (Lifted.sum positive target
      ((orders index).corners.flatMap fun corner => [incoming incidence corner, outgoing incidence corner])).inverse = _
  rewrite [sums]
  rfl

/-- The ordinary target expression evaluates to the original occurrence contribution. -/
theorem vertexContribution_old_evaluate (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (index : Fin vertexCount) :
    (Turning.Expression.vertexContribution (realization := (realization incidence orders links original saved).bank)
      (orders := orderVector incidence orders) (vertex owner index)).evaluate
        (commonParameter incidence orders links original saved positive maps factorPositive) =
    Occurrence.vertexContribution original.bank (orders index) positive maps factorPositive :=
  (Occurrence.vertexContribution_eq_evaluate (orders := orderVector incidence orders)
    (commonParameter incidence orders links original saved positive maps factorPositive)
    (vertex owner index)).symm.trans
      (vertexContribution_old incidence orders links original saved positive maps factorPositive index)

/-- Construct the unique empty target map bank when the original face bank is empty. -/
@[expose] def commonParameter_noFaces {source : Stokes.Triangulation vertexCount 0}
    {sourceGluing : Gluing source} {sourceInputs : VectorData FaceData 0}
    (incidence : OccurrenceIncidence sourceGluing)
    (orders : Fin vertexCount → LinkOrder source)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence sourceInputs) (saved : Locals original.bank)
    (positive : 0 < parameter) : CommonParameter (realization incidence orders links original saved).bank parameter :=
  CommonParameter.ofMaps positive (DependentVector.ofFn (fun index => Fin.elim0 index))
    (fun index => Fin.elim0 index)

/-- With no original faces, the empty target and original orders retain the same selected unit turn. -/
theorem vertexContribution_old_noFaces {source : Stokes.Triangulation vertexCount 0}
    {sourceGluing : Gluing source} {sourceInputs : VectorData FaceData 0}
    (incidence : OccurrenceIncidence sourceGluing)
    (orders : Fin vertexCount → LinkOrder source)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence sourceInputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (sourceInputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (targetCommon : CommonParameter (realization incidence orders links original saved).bank parameter)
    (index : Fin vertexCount) :
    Occurrence.vertexContribution (realization incidence orders links original saved).bank
      (orderVector incidence orders (vertex source index)) targetCommon.positive targetCommon.maps
      targetCommon.factor_positive =
    Occurrence.vertexContribution original.bank (orders index) positive maps factorPositive := by
  have empty : (orders index).corners = [] := by
    cases (orders index).corners with
    | nil => rfl
    | cons first _ => exact Fin.elim0 first.face
  have targetEmpty : (orderVector incidence orders (vertex source index)).corners = [] := by
    rewrite [orderVector_apply, orders_vertex]
    change (orders index).corners.flatMap _ = []
    rewrite [empty]
    rfl
  rewrite [Occurrence.vertexContribution_empty _ _ _ _ _ targetEmpty,
    Occurrence.vertexContribution_empty _ _ _ _ _ empty]
  rewrite [orderVector_apply, orders_vertex]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
