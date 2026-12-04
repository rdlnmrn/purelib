module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Defect

/-! # Midpoint contributions in occurrence refinement

The retained edge-cell orders read the actual child sectors from each original
face's saved split and positive common-parameter map. -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence LinkOrder)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (child triangulation boundaryCorner boundaryMidpointOrder interiorMidpointOrder
   orderVector orderVector_apply orders_boundary orders_interior)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
  (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank)
  (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)

/-- The two actual children of any original side contribute one lifted half turn.

Both sectors use the same saved split and the positive map of that original face. -/
theorem midpoint_side_sum (corner : Corner owner) :
    Lifted.sum positive
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive)
      [⟨child corner 0, 1⟩, ⟨child corner 1, 0⟩] = Lifted.halfTurn positive := by
  let readCorner := Occurrence.corner (realization incidence orders links original saved).bank positive
    (commonParameter incidence orders links original saved positive maps factorPositive).maps
    (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  let first := readCorner ⟨child corner 0, 1⟩
  let second := readCorner ⟨child corner 1, 0⟩
  let split := (saved.get corner.face).split corner.position
  let move := Lifted.transport (maps.get corner.face) (factorPositive corner.face) positive
  have firstRead := child_corner_saved incidence orders links original saved positive maps factorPositive corner 0 1
  have secondRead := child_corner_saved incidence orders links original saved positive maps factorPositive corner 1 0
  calc
    _ = Lifted.compose first second := congrArg (Lifted.compose first) (Lifted.compose_zero positive second)
    _ = Lifted.compose (move (split.cornerTurn 0 1)) (move (split.cornerTurn 1 0)) :=
      congrArg₂ Lifted.compose firstRead secondRead
    _ = move (Lifted.compose (split.cornerTurn 0 1) (split.cornerTurn 1 0)) :=
      (Lifted.transport_compose (maps.get corner.face) (factorPositive corner.face) positive _ _).symm
    _ = move _ := congrArg move split.boundary_sum
    _ = _ := Lifted.transport_halfTurn _ _ _ _

/-- The actual boundary midpoint path has a complete lifted half turn. -/
theorem boundaryMidpoint_sum (index : Fin owner.boundary.length) :
    Lifted.sum positive
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive)
      (boundaryMidpointOrder incidence index).corners = Lifted.halfTurn positive := by
  let target : Corner (triangulation incidence) → Lifted parameter :=
    Occurrence.corner (realization incidence orders links original saved).bank positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  change Lifted.sum positive target
    [⟨child (boundaryCorner incidence index) 0, 1⟩,
     ⟨child (boundaryCorner incidence index) 1, 0⟩] = _
  exact midpoint_side_sum incidence orders links original saved positive maps factorPositive _

/-- The actual interior midpoint cycle has a complete lifted full turn.

The two half turns come from the two oriented occurrences of the same original
edge cell; no equality of endpoint labels is used. -/
theorem interiorMidpoint_sum (index : Fin owner.internalEdges.length) :
    Lifted.sum positive
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive)
      (interiorMidpointOrder incidence index).corners = Lifted.fullTurn positive := by
  let target : Corner (triangulation incidence) → Lifted parameter :=
    Occurrence.corner (realization incidence orders links original saved).bank positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  let forward := incidence.corner (.interior index false)
  let reverse := incidence.corner (.interior index true)
  let first : List (Corner (triangulation incidence)) :=
    [⟨child forward 0, 1⟩, ⟨child forward 1, 0⟩]
  let last : List (Corner (triangulation incidence)) :=
    [⟨child reverse 0, 1⟩, ⟨child reverse 1, 0⟩]
  have corners : (interiorMidpointOrder incidence index).corners = first ++ last := rfl
  have firstSum : Lifted.sum positive target first = Lifted.halfTurn positive :=
    midpoint_side_sum incidence orders links original saved positive maps factorPositive forward
  have lastSum : Lifted.sum positive target last = Lifted.halfTurn positive :=
    midpoint_side_sum incidence orders links original saved positive maps factorPositive reverse
  calc
    _ = Lifted.sum positive target (first ++ last) := congrArg (Lifted.sum positive target) corners
    _ = Lifted.compose (Lifted.sum positive target first) (Lifted.sum positive target last) :=
      Lifted.sum_append positive target first last
    _ = Lifted.compose (Lifted.halfTurn positive) (Lifted.halfTurn positive) :=
      congrArg₂ Lifted.compose firstSum lastSum
    _ = Lifted.fullTurn positive := Lifted.halfTurn_compose positive

/-- The actual boundary midpoint has zero lifted contribution. -/
theorem vertexContribution_boundaryMidpoint (index : Fin owner.boundary.length) :
    Occurrence.vertexContribution (realization incidence orders links original saved).bank
      (orderVector incidence orders (OccurrenceRefinement.midpoint (.boundary index))) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive =
    Lifted.zero positive := by
  unfold Occurrence.vertexContribution
  rewrite [orderVector_apply, orders_boundary]
  change Lifted.compose (Lifted.halfTurn positive) (Lifted.sum positive _
    (boundaryMidpointOrder incidence index).corners).inverse = _
  rewrite [boundaryMidpoint_sum]
  exact Lifted.compose_inverse _

/-- The actual interior midpoint has zero lifted contribution. -/
theorem vertexContribution_interiorMidpoint (index : Fin owner.internalEdges.length) :
    Occurrence.vertexContribution (realization incidence orders links original saved).bank
      (orderVector incidence orders (OccurrenceRefinement.midpoint (.interior index))) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive =
    Lifted.zero positive := by
  unfold Occurrence.vertexContribution
  rewrite [orderVector_apply, orders_interior]
  change Lifted.compose (Lifted.fullTurn positive) (Lifted.sum positive _
    (interiorMidpointOrder incidence index).corners).inverse = _
  rewrite [interiorMidpoint_sum]
  exact Lifted.compose_inverse _

/-- The ordinary boundary midpoint expression evaluates to zero. -/
theorem vertexContribution_boundaryMidpoint_evaluate (index : Fin owner.boundary.length) :
    (Turning.Expression.vertexContribution (realization := (realization incidence orders links original saved).bank)
      (orders := orderVector incidence orders)
      (OccurrenceRefinement.midpoint (.boundary index))).evaluate
        (commonParameter incidence orders links original saved positive maps factorPositive) = Lifted.zero positive :=
  (Occurrence.vertexContribution_eq_evaluate (orders := orderVector incidence orders)
    (commonParameter incidence orders links original saved positive maps factorPositive) _).symm.trans
      (vertexContribution_boundaryMidpoint incidence orders links original saved positive maps factorPositive index)

/-- The ordinary interior midpoint expression evaluates to zero. -/
theorem vertexContribution_interiorMidpoint_evaluate (index : Fin owner.internalEdges.length) :
    (Turning.Expression.vertexContribution (realization := (realization incidence orders links original saved).bank)
      (orders := orderVector incidence orders)
      (OccurrenceRefinement.midpoint (.interior index))).evaluate
        (commonParameter incidence orders links original saved positive maps factorPositive) = Lifted.zero positive :=
  (Occurrence.vertexContribution_eq_evaluate (orders := orderVector incidence orders)
    (commonParameter incidence orders links original saved positive maps factorPositive) _).symm.trans
      (vertexContribution_interiorMidpoint incidence orders links original saved positive maps factorPositive index)

/-- A checked zero-face source has no boundary-cell index.

The original incidence assigns every boundary slot an actual original corner,
whose face index cannot exist when the face bank is empty. -/
theorem noFaces_boundaryIndex {source : Stokes.Triangulation vertexCount 0}
    {sourceGluing : Gluing source} (checked : OccurrenceIncidence sourceGluing)
    (index : Fin source.boundary.length) : False :=
  Fin.elim0 (checked.corner (.boundary index)).face

/-- A checked zero-face source has no interior-cell index.

Either original orientation would select a corner with an impossible face index. -/
theorem noFaces_interiorIndex {source : Stokes.Triangulation vertexCount 0}
    {sourceGluing : Gluing source} (checked : OccurrenceIncidence sourceGluing)
    (index : Fin source.internalEdges.length) : False :=
  Fin.elim0 (checked.corner (.interior index false)).face

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
