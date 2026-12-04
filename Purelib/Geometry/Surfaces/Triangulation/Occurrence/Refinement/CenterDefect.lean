module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Defect
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.CenterLink
import Purelib.Data.List.Permutation

/-! # Lifted corners at an occurrence-refinement center

The center cycle reads the saved splits of one original face and transports
those actual corners through that face's positive common-parameter map.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (centerCorner centerOrder centerPositions child orderVector orders_center orderVector_apply)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- The two saved midpoint sectors compose to the saved insertion's center sector.

The opposite-corner split retains both actual child lifts and the insertion
face adopts the same cached sector. -/
theorem local_center_split (bank : FaceBank owner inputs) (saved : Locals bank)
    (face : Fin (remaining + 1)) (position : Fin 3) :
    Lifted.compose (((saved.get face).split position).cornerTurn 0 2)
      (((saved.get face).split position).cornerTurn 1 2) =
      (saved.get face).insertion.cornerTurn position 2 := by
  have result := ((saved.get face).split position).opposite_corner
  change Lifted.compose (((saved.get face).split position).cornerTurn 0 2)
      (((saved.get face).split position).cornerTurn 1 2) =
      (insertedFaceOf bank face (saved.get face).insertion position).cornerTurn 2 at result
  exact result.trans (insertedFaceOf_cornerTurn bank face (saved.get face).insertion position 2)

/-- Both actual target corners at one midpoint split compose to the transported insertion sector.

Both target readings use their original face's positive parameter map and the
same retained split. -/
theorem center_split_common (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    (face : Fin (remaining + 1)) (position : Fin 3) :
    Lifted.compose
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
        (centerCorner incidence ⟨face, position⟩ 0))
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
        (centerCorner incidence ⟨face, position⟩ 1)) =
    Lifted.transport (maps.get face) (factorPositive face) positive
      ((saved.get face).insertion.cornerTurn position 2) := by
  let corner : Corner owner := ⟨face, position⟩
  let split := (saved.get face).split position
  let move := Lifted.transport (maps.get face) (factorPositive face) positive
  have first := child_corner_saved incidence orders links original saved positive maps factorPositive corner 0 2
  have second := child_corner_saved incidence orders links original saved positive maps factorPositive corner 1 2
  calc
    _ = Lifted.compose (move (split.cornerTurn 0 2)) (move (split.cornerTurn 1 2)) :=
      congrArg₂ Lifted.compose first second
    _ = move (Lifted.compose (split.cornerTurn 0 2) (split.cornerTurn 1 2)) :=
      (Lifted.transport_compose (maps.get face) (factorPositive face) positive _ _).symm
    _ = _ := congrArg move (local_center_split original.bank saved face position)

/-- The actual six center sectors, in incidence order, sum to one full lifted turn.

Each midpoint pair recovers its saved insertion sector. The three insertion
sectors form a full turn before transport through the original face's map. -/
theorem center_sum (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin (remaining + 1)) :
    Lifted.sum positive
      (Occurrence.corner (realization incidence orders links original saved).bank positive
        (commonParameter incidence orders links original saved positive maps factorPositive).maps
        (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive)
      (centerOrder incidence face).corners = Lifted.fullTurn positive := by
  let read := Occurrence.corner (realization incidence orders links original saved).bank positive
    (commonParameter incidence orders links original saved positive maps factorPositive).maps
    (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  let pair := fun position : Fin 3 => Lifted.compose
    (read (centerCorner incidence ⟨face, position⟩ 0))
    (read (centerCorner incidence ⟨face, position⟩ 1))
  have split (position : Fin 3) : pair position =
      Lifted.transport (maps.get face) (factorPositive face) positive
        ((saved.get face).insertion.cornerTurn position 2) :=
    center_split_common incidence orders links original saved positive maps factorPositive face position
  have ordering : List.Perm
      ([(0, 0), (2, 1), (2, 0), (1, 1), (1, 0), (0, 1)] : List (Fin 3 × Fin 2))
      [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] := by
    apply List.Perm.cons
    apply List.Perm.trans (Permutation.symm
      (Permutation.move_head (0, 1) [(2, 1), (2, 0), (1, 1), (1, 0)] []))
    apply List.Perm.cons
    apply List.Perm.trans (Permutation.symm
      (Permutation.move_head (1, 0) [(2, 1), (2, 0), (1, 1)] []))
    apply List.Perm.cons
    apply List.Perm.trans (Permutation.symm
      (Permutation.move_head (1, 1) [(2, 1), (2, 0)] []))
    apply List.Perm.cons
    exact Permutation.symm
      (Permutation.move_head (2, 0) [(2, 1)] [])
  have grouped : Lifted.sum positive read (centerOrder incidence face).corners =
      Lifted.compose (Lifted.compose (pair 0) (pair 1)) (pair 2) := by
    have rearranged := Lifted.sum_permutation positive read
      (Permutation.map
        (fun entry => centerCorner incidence ⟨face, entry.1⟩ entry.2) ordering)
    change Lifted.sum positive read (centerOrder incidence face).corners =
      Lifted.sum positive read
        [centerCorner incidence ⟨face, 0⟩ 0, centerCorner incidence ⟨face, 0⟩ 1,
         centerCorner incidence ⟨face, 1⟩ 0, centerCorner incidence ⟨face, 1⟩ 1,
         centerCorner incidence ⟨face, 2⟩ 0, centerCorner incidence ⟨face, 2⟩ 1] at rearranged
    apply rearranged.trans
    dsimp only [Lifted.sum, pair]
    rewrite [Lifted.compose_zero]
    simp only [Lifted.compose_assoc, -eq_self, -iff_self]
    rfl
  change Lifted.sum positive read (centerOrder incidence face).corners = _
  rewrite [grouped, split, split, split, ← Lifted.transport_compose, ← Lifted.transport_compose,
    (saved.get face).insertion.interior_sum, Lifted.transport_fullTurn]
  rfl

/-- Every original face center has zero full lifted contribution in the ordinary refinement.

The link is the actual six-occurrence cycle, and each corner consumes its
saved split and the original face's positive parameter map. -/
theorem vertexContribution_center (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin (remaining + 1)) :
    Occurrence.vertexContribution (realization incidence orders links original saved).bank
      (orderVector incidence orders (OccurrenceRefinement.center face)) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive =
    Lifted.zero positive := by
  unfold Occurrence.vertexContribution
  rewrite [orderVector_apply, orders_center]
  change Lifted.compose (Lifted.fullTurn positive) _ = _
  rewrite [center_sum]
  exact Lifted.compose_inverse _

/-- The ordinary target expression evaluates to zero at every original face center. -/
theorem vertexContribution_center_evaluate (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin (remaining + 1)) :
    (Turning.Expression.vertexContribution (realization := (realization incidence orders links original saved).bank)
      (orders := orderVector incidence orders)
      (OccurrenceRefinement.center face)).evaluate
        (commonParameter incidence orders links original saved positive maps factorPositive) =
    Lifted.zero positive :=
  (Occurrence.vertexContribution_eq_evaluate (orders := orderVector incidence orders)
    (commonParameter incidence orders links original saved positive maps factorPositive)
    (OccurrenceRefinement.center face)).symm.trans
      (vertexContribution_center incidence orders links original saved positive maps factorPositive face)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
