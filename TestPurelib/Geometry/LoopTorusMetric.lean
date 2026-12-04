module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Defect
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Defect
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Basic
public import TestPurelib.Topology.Surface.LoopTorus

/-! # Metric checks on the original one-vertex loop torus -/

public section

namespace TestPurelib.Geometry.LoopTorusMetric

open TestPurelib.Topology.Surface
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation (Corner LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (triangulation targetIncidence parentCorner childSide child_parentCorner orderVector vertex)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)

/-- The Euclidean metric on each original local chart. -/
@[expose] def form : Gram Rational := Gram.ofCoefficients 1 0 1

/-- The first oriented half of the unit square. -/
@[expose] def firstPoints : VectorData (Point Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 0⟩ else ⟨1, 1⟩

/-- The second oriented half of the unit square. -/
@[expose] def secondPoints : VectorData (Point Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 1⟩ else ⟨0, 1⟩

/-- Both local charts indexed by the original two faces. -/
@[expose] def inputs : VectorData FaceData 2 := vectorOfFn fun index =>
  if index.val = 0 then ⟨form, firstPoints⟩ else ⟨form, secondPoints⟩

/-- Both actual original face preparations succeed. -/
theorem admitted (index : Fin 2) : (Face.prepare LoopTorus.owner index (inputs index)).Accepted := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  by_cases first : index.val = 0
  · rewrite [ite_eq_left first]
    change True
    exact True.intro
  · rewrite [ite_eq_right first]
    change True
    exact True.intro

/-- The original face bank retains the actual preparation outcomes. -/
@[expose] def bank : FaceBank LoopTorus.owner inputs := FaceBank.ofConditions LoopTorus.owner inputs admitted

/-- The original cache reads the expected local quadrance at each face position. -/
private theorem cached_quadrance (index : Fin 2) (position : Fin 3) :
    (bank.get index).quadrances position =
      if index.val = 0 then (if position.val = 2 then 2 else 1)
      else (if position.val = 0 then 2 else 1) := by
  rewrite [(bank.get index).quadrance_readback]
  unfold inputs
  rewrite [vectorOfFn_apply]
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  by_cases first : index.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first]
    rcases positions with h | h | h <;> cases h <;> decide
  · rewrite [ite_eq_right first, ite_eq_right first]
    rcases positions with h | h | h <;> cases h <;> decide

/-- The three original cell slots select the specified ordered original corners. -/
private theorem original_pairs :
    LoopTorus.incidence.corner (.interior ⟨0, by decide⟩ false) = (⟨0, 0⟩ : Corner LoopTorus.owner) ∧
    LoopTorus.incidence.corner (.interior ⟨0, by decide⟩ true) = (⟨1, 1⟩ : Corner LoopTorus.owner) ∧
    LoopTorus.incidence.corner (.interior ⟨1, by decide⟩ false) = (⟨0, 1⟩ : Corner LoopTorus.owner) ∧
    LoopTorus.incidence.corner (.interior ⟨1, by decide⟩ true) = (⟨1, 2⟩ : Corner LoopTorus.owner) ∧
    LoopTorus.incidence.corner (.interior ⟨2, by decide⟩ false) = (⟨0, 2⟩ : Corner LoopTorus.owner) ∧
    LoopTorus.incidence.corner (.interior ⟨2, by decide⟩ true) = (⟨1, 0⟩ : Corner LoopTorus.owner) := by decide

/-- Every original internal cell matches in the retained face bank. -/
theorem matched (cell : Fin LoopTorus.owner.internalEdges.length) :
    Occurrence.MatchedEdge LoopTorus.incidence bank cell := by
  unfold Occurrence.MatchedEdge Realization.edgeQuadrance
  rewrite [cached_quadrance, cached_quadrance]
  exact (by decide : ∀ cell : Fin LoopTorus.owner.internalEdges.length,
    (if (LoopTorus.incidence.corner (.interior cell false)).face.val = 0 then
      (if (LoopTorus.incidence.corner (.interior cell false)).position.val = 2 then (2 : Rational) else 1)
    else (if (LoopTorus.incidence.corner (.interior cell false)).position.val = 0 then 2 else 1)) =
    (if (LoopTorus.incidence.corner (.interior cell true)).face.val = 0 then
      (if (LoopTorus.incidence.corner (.interior cell true)).position.val = 2 then (2 : Rational) else 1)
    else (if (LoopTorus.incidence.corner (.interior cell true)).position.val = 0 then 2 else 1))) cell

/-- The first, second and third original edge cells have quadrances one, one and two. -/
private theorem cell_quadrances :
    Realization.edgeQuadrance bank (LoopTorus.incidence.corner (.interior ⟨0, by decide⟩ false)) = 1 ∧
    Realization.edgeQuadrance bank (LoopTorus.incidence.corner (.interior ⟨1, by decide⟩ false)) = 1 ∧
    Realization.edgeQuadrance bank (LoopTorus.incidence.corner (.interior ⟨2, by decide⟩ false)) = 2 := by
  unfold Realization.edgeQuadrance
  rewrite [cached_quadrance, cached_quadrance, cached_quadrance]
  decide

/-- The actual occurrence preparation accepts the two original square charts. -/
private theorem preparationAccepted : (Occurrence.prepare LoopTorus.incidence inputs).Accepted := by
  rewrite [Occurrence.prepare_of_conditions LoopTorus.incidence admitted matched]
  exact True.intro

/-- Successful preparation retains the very face bank whose quadrances were checked. -/
private theorem preparationBank :
    (match Occurrence.prepare LoopTorus.incidence inputs with
    | .matching result => result.bank = bank
    | _ => False) := by
  rewrite [Occurrence.prepare_of_conditions LoopTorus.incidence admitted matched]
  rfl

/-- The supplied original matching retains this loop torus's original bank and incidence. -/
@[expose] def originalMatching : Occurrence.Matching LoopTorus.incidence inputs := ⟨bank, matched⟩

/-- Each original square chart has unit determinant. -/
theorem original_parameter (index : Fin 2) : (inputs index).form.determinant = 1 := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  by_cases first : index.val = 0
  · rewrite [ite_eq_left first]
    decide
  · rewrite [ite_eq_right first]
    decide

/-- Each map belongs to its actual original face and keeps the unit factor. -/
@[expose] def originalMap (index : Fin 2) :
    Pair.ParameterMap Rational (inputs index).form.determinant 1 :=
  Pair.ParameterMap.ofFactor 1 (by decide) (by
    rewrite [original_parameter index]
    decide)

/-- The dependent map bank uses the two original face indices. -/
@[expose] def originalMaps := DependentVector.ofFn originalMap

/-- Both retained original map factors are positive. -/
theorem originalMaps_positive (index : Fin 2) : 0 < (originalMaps.get index).factor := by
  unfold originalMaps
  rewrite [DependentVector.ofFn_get]
  exact (by decide : (0 : Rational) < 1)

/-- The original loop-torus link evaluates its actual six ordered corner occurrences. -/
private theorem original_contribution :
    Occurrence.vertexContribution originalMatching.bank LoopTorus.order (by decide) originalMaps
        originalMaps_positive =
      Lifted.compose (Lifted.fullTurn (by decide))
        (Lifted.sum (by decide) (Occurrence.corner originalMatching.bank (by decide) originalMaps
          originalMaps_positive) [⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩]).inverse := by
  rfl

/-- The original six transported corners leave no complete winding in the actual contribution. -/
private theorem original_contribution_winding :
    (Occurrence.vertexContribution originalMatching.bank LoopTorus.order (by decide) originalMaps
      originalMaps_positive).winding = 0 := by decide

/-- Empty submitted paths and cycles retain their distinct half and full units. -/
private theorem empty_orders :
    Occurrence.vertexContribution originalMatching.bank (LinkOrder.path []) (by decide) originalMaps
        originalMaps_positive = Lifted.halfTurn (by decide) ∧
    Occurrence.vertexContribution originalMatching.bank (LinkOrder.cycle []) (by decide) originalMaps
        originalMaps_positive = Lifted.fullTurn (by decide) := by
  constructor
  · exact Occurrence.vertexContribution_empty _ _ _ _ _ rfl
  · exact Occurrence.vertexContribution_empty _ _ _ _ _ rfl

/-- The actual cached insertions and midpoint splits for both original faces. -/
private def saved := Occurrence.Refinement.locals bank

/-- Refinement matches all target cells using the original matching and saved local subdivisions. -/
private def refined := Occurrence.Refinement.matching LoopTorus.incidence originalMatching saved

/-- All twelve actual child faces retain their original outgoing half-edge quadrance. -/
private theorem child_half_quadrances (index : Fin 12) :
    (refined.bank.get index).quadrances 0 = (1 / 2 : Rational) ^ 2 *
      (if (parentCorner (owner := LoopTorus.owner) index).face.val = 0 then
        (if (parentCorner (owner := LoopTorus.owner) index).position.val = 2 then 2 else 1)
      else (if (parentCorner (owner := LoopTorus.owner) index).position.val = 0 then 2 else 1)) := by
  have reading := Occurrence.Refinement.targetBank_half LoopTorus.incidence bank
    (Occurrence.Refinement.Local.bank bank) (parentCorner (owner := LoopTorus.owner) index)
    (childSide (owner := LoopTorus.owner) index)
  rewrite (config := {transparency := .default}) [child_parentCorner, cached_quadrance] at reading
  have half : (if (childSide (owner := LoopTorus.owner) index).val = 0 then (1 / 2 : Rational)
      else 1 - 1 / 2) = 1 / 2 := by
    have sides : childSide (owner := LoopTorus.owner) index = 0 ∨ childSide (owner := LoopTorus.owner) index = 1 :=
      (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) (childSide (owner := LoopTorus.owner) index)
    rcases sides with first | second
    · rewrite [first]
      decide
    · rewrite [second]
      decide
  rewrite [half] at reading
  exact reading

/-- All eighteen actual target internal seams have matching cached quadrances. -/
private theorem target_seams (index : Fin 18) :
    Occurrence.MatchedEdge (targetIncidence LoopTorus.incidence) refined.bank index :=
  refined.matched index

/-- The original loop torus supplies its retained cyclic order at its only vertex. -/
private def originalOrders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The supplied original order has the actual checked occurrence link. -/
private theorem originalLinks (index : Fin 1) :
    LoopTorus.incidence.VertexLink index (originalOrders index) := by
  have eq : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- The ordinary refined realization uses the original matching and saved subdivisions. -/
private def ordinary :=
  Occurrence.Refinement.realization LoopTorus.incidence originalOrders originalLinks originalMatching saved

/-- The ordinary realization retains the exact twelve-face target matching bank. -/
private theorem ordinary_bank : ordinary.bank = refined.bank := by rfl

/-- Every actual target seam matches in the ordinary manifold's retained bank. -/
private theorem ordinary_seams (index : Fin 18) :
    Realization.MatchedEdge
      (Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.manifold
        LoopTorus.incidence originalOrders originalLinks) ordinary.bank index :=
  ordinary.matched index

/-- Each ordinary child retains the same half-edge quadrance read from the saved target bank. -/
private theorem ordinary_half_quadrances (index : Fin 12) :
    (ordinary.bank.get index).quadrances 0 = (1 / 2 : Rational) ^ 2 *
      (if (parentCorner (owner := LoopTorus.owner) index).face.val = 0 then
        (if (parentCorner (owner := LoopTorus.owner) index).position.val = 2 then 2 else 1)
      else (if (parentCorner (owner := LoopTorus.owner) index).position.val = 0 then 2 else 1)) := by
  rewrite [ordinary_bank]
  exact child_half_quadrances index

/-- All six original loop-torus corners split into their actual ordinary target lifts. -/
private theorem ordinary_corner_splits (face : Fin 2) (position : Fin 3) :
    Lifted.compose
      (Occurrence.Refinement.realizationChildCornerTurn LoopTorus.incidence originalOrders originalLinks
        originalMatching saved ⟨face, position⟩ 0 0)
      (Occurrence.Refinement.realizationChildCornerTurn LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (⟨face, position⟩ : Corner LoopTorus.owner).previous 1 1) =
      (bank.get face).cornerTurn position :=
  Occurrence.Refinement.realization_corner_split LoopTorus.incidence originalOrders originalLinks
    originalMatching saved ⟨face, position⟩

/-- The actual old loop-torus vertex retains its complete signed contribution after refinement. -/
private theorem ordinary_old_contribution :
    Occurrence.vertexContribution ordinary.bank
      (orderVector LoopTorus.incidence originalOrders (vertex LoopTorus.owner 0)) (by decide)
      (Occurrence.Refinement.commonParameter LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (by decide) originalMaps originalMaps_positive).maps
      (Occurrence.Refinement.commonParameter LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (by decide) originalMaps originalMaps_positive).factor_positive =
    Occurrence.vertexContribution originalMatching.bank LoopTorus.order (by decide) originalMaps
      originalMaps_positive :=
  Occurrence.Refinement.vertexContribution_old LoopTorus.incidence originalOrders originalLinks
    originalMatching saved (by decide) originalMaps originalMaps_positive 0

/-- The ordinary target expression evaluates using the same original loop-torus contribution. -/
private theorem ordinary_old_evaluation :
    (Turning.Expression.vertexContribution (realization := ordinary.bank)
      (orders := orderVector LoopTorus.incidence originalOrders) (vertex LoopTorus.owner 0)).evaluate
      (Occurrence.Refinement.commonParameter LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (by decide) originalMaps originalMaps_positive) =
    Occurrence.vertexContribution originalMatching.bank LoopTorus.order (by decide) originalMaps
      originalMaps_positive :=
  Occurrence.Refinement.vertexContribution_old_evaluate LoopTorus.incidence originalOrders originalLinks
    originalMatching saved (by decide) originalMaps originalMaps_positive 0

/-- The refined actual old vertex retains the original signed winding. -/
private theorem ordinary_old_contribution_winding :
    (Occurrence.vertexContribution ordinary.bank
      (orderVector LoopTorus.incidence originalOrders (vertex LoopTorus.owner 0)) (by decide)
      (Occurrence.Refinement.commonParameter LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (by decide) originalMaps originalMaps_positive).maps
      (Occurrence.Refinement.commonParameter LoopTorus.incidence originalOrders originalLinks
        originalMatching saved (by decide) originalMaps originalMaps_positive).factor_positive).winding = 0 := by
  rewrite [ordinary_old_contribution]
  exact original_contribution_winding

/-- A second copy of the first chart disagrees at an original paired cell. -/
@[expose] def mismatchedInputs : VectorData FaceData 2 := vectorOfFn fun _ => ⟨form, firstPoints⟩

/-- Two checked cells determine the first failure in the original three-cell scan. -/
private theorem check_second_failure (predicate : Fin 3 → Prop) (decision : DecidablePred predicate)
    (first : predicate 0) (second : ¬ predicate 1) :
    @Purelib.Data.Fin.Check.check 3 predicate decision = .invalid 1 second := by
  have next : ¬ predicate (0 : Fin 2).succ := second
  change @dite _ (predicate 0) (decision 0) _ _ = _
  rewrite [dite_eq_left first]
  have tailFailed : @Purelib.Data.Fin.Check.check 2 (fun index => predicate index.succ)
      (fun index => decision index.succ) = .invalid 0 next := by
    change @dite _ (predicate (0 : Fin 2).succ) (decision (0 : Fin 2).succ) _ _ = _
    exact dite_eq_right next
  rewrite [tailFailed]
  rfl

/-- Read the first mismatched index from the actual original metric check. -/
@[expose] def mismatchIndex : Occurrence.Preparation LoopTorus.incidence mismatchedInputs → Option Nat
  | .mismatch _ index _ => some index.val
  | _ => none

/-- The executable checker identifies the second original cell as the first mismatch. -/
theorem preparationMismatch : mismatchIndex (Occurrence.prepare LoopTorus.incidence mismatchedInputs) = some 1 := by
  have admittedMismatch (index : Fin 2) :
      (Face.prepare LoopTorus.owner index (mismatchedInputs index)).Accepted := by
    unfold mismatchedInputs
    rewrite [vectorOfFn_apply]
    change True
    exact True.intro
  let mismatchedBank := FaceBank.ofConditions LoopTorus.owner mismatchedInputs admittedMismatch
  have first : Occurrence.MatchedEdge LoopTorus.incidence mismatchedBank ⟨0, by decide⟩ := by
    change (1 : Rational) = 1
    rfl
  have second : ¬ Occurrence.MatchedEdge LoopTorus.incidence mismatchedBank ⟨1, by decide⟩ := by
    change (1 : Rational) ≠ 2
    decide
  let predicate : Fin 3 → Prop := Occurrence.MatchedEdge LoopTorus.incidence mismatchedBank
  let decision : DecidablePred predicate := Occurrence.matchedEdgeDecidable LoopTorus.incidence mismatchedBank
  have checked := check_second_failure predicate decision first second
  unfold mismatchIndex Occurrence.prepare
  rewrite [FaceBank.prepare_of_conditions admittedMismatch]
  dsimp only
  rewrite (config := {transparency := .default}) [checked]
  rfl

end TestPurelib.Geometry.LoopTorusMetric

end
