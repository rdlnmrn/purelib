module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-!
# Distinct clocks of all original square-corner slots on one signed occurrence

Each original corner slot retains either its exact unique hit or exclusion
at every unit clock. The clock word orders those hits by their numerical
clock. It identifies equal clocks only in that word, so slots with the
same pullback ray remain independently available for signed classification.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Rational
open Affine.Segment
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- An exact positive base-ray hit at one of the original signed occurrence's clocks. -/
abbrev CornerHit (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (slot : Fin 4) (clock : Rational) : Prop :=
  Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
    (cornerBaseDirection curve slot) clock

/-- The scalar determinant at a transverse ray contact factors through its exact clock. -/
private theorem ray_transverse {first last direction : Canonical} {clock : Rational}
    (hit : Ray.Hit first last direction clock)
    (notCollinear : ¬ ∀ time : Rational,
      Affine.Triangle.determinant 0 direction (Affine.line first (last - first) time) = 0) :
    let determinant := Affine.Triangle.determinant 0 direction
    let slope := determinant last - determinant first
    slope ≠ 0 ∧ ∀ time : Rational,
      determinant (Affine.line first (last - first) time) = (time - clock) * slope := by
  let determinant := Affine.Triangle.determinant 0 direction
  let slope := determinant last - determinant first
  have affine (time : Rational) :
      determinant (Affine.line first (last - first) time) = determinant first + time * slope :=
    Affine.Triangle.determinant_line 0 direction first last time
  have startAtClock := (affine clock).symm.trans (Ray.Hit.determinant_eq_zero hit)
  have crossing (time : Rational) :
      determinant (Affine.line first (last - first) time) = (time - clock) * slope := by
    calc
      _ = determinant first + time * slope := affine time
      _ = (determinant first + clock * slope) + (time - clock) * slope := by ring1
      _ = (time - clock) * slope := by rw [startAtClock]; ring1
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    apply notCollinear
    intro time
    have product := congrArg (fun value : Rational => (time - clock) * value) zero
    exact (crossing time).trans (product.trans (Rat.Fraction.Field.mul_zero_direct _))
  exact ⟨slopeNonzero, crossing⟩

/-- The original base ray determinant changes linearly through its exact hit with nonzero slope.

The slope is the endpoint determinant difference for the same signed
occurrence. The affine identity holds at every rational clock, including
the neighboring spans of a transverse interior hit.
-/
theorem cornerHit_transverse
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (slot : Fin 4) {clock : Rational}
    (hit : CornerHit saved source slot clock) :
    let key := (saved.occurrences.get source).key
    let direction := cornerBaseDirection curve slot
    let determinant := Affine.Triangle.determinant 0 direction
    let slope := determinant key.2 - determinant key.1
    slope ≠ 0 ∧ ∀ time : Rational,
      determinant ((saved.occurrences.get source).point time) = (time - clock) * slope := by
  let occurrence := saved.occurrences.get source
  let direction := cornerBaseDirection curve slot
  have ray := ray_transverse hit (source_not_collinear saved source (cornerBaseDirection_ne_zero curve slot))
  exact ⟨ray.1, fun time =>
    (congrArg (Affine.Triangle.determinant 0 direction) (occurrence.point_eq time)).trans (ray.2 time)⟩

/-- The original corner slot either has one exact hit or excludes every candidate clock. -/
abbrev CornerSlot (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (slot : Fin 4) : Type :=
  PSum
    {clock : Rational // CornerHit saved source slot clock ∧
      ∀ time, CornerHit saved source slot time → time = clock}
    (∀ time, ¬ CornerHit saved source slot time)

/-- The complete original four-slot corner check of a single signed occurrence. -/
abbrev CornerHits (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) : Type 1 :=
  DependentVector fun slot : Fin 4 => CornerSlot saved source slot

/-- Retain the exact clock or exclusion of a supplied noncollinear affine crossing. -/
private def crossingHit (first last direction : Canonical)
    (crossing : Ray.Crossing first last direction)
    (notCollinear : ¬ ∀ time : Rational,
      Affine.Triangle.determinant 0 direction (Affine.line first (last - first) time) = 0) :
    PSum
      {clock : Rational // Ray.Hit first last direction clock ∧
        ∀ time, Ray.Hit first last direction time → time = clock}
      (∀ time, ¬ Ray.Hit first last direction time) :=
  match crossing with
  | .transverse clock _ unique (.isTrue hit) =>
      .inl ⟨clock, hit, fun time other => unique time other.determinant_eq_zero⟩
  | .transverse _ _ unique (.isFalse miss) =>
      .inr fun time hit => miss (unique time hit.determinant_eq_zero ▸ hit)
  | .parallel excluded => .inr fun time hit => excluded time hit.determinant_eq_zero
  | .collinear aligned => (notCollinear aligned).elim

/-- Retain the certified hit or exclusion at every original slot in its fixed order. -/
def prepareCornerHits (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) : CornerHits saved source :=
  let key := (saved.occurrences.get source).key
  let crossings := cornerClocks saved source
  DependentVector.ofFn fun slot =>
    crossingHit key.1 key.2 (cornerBaseDirection curve slot) (crossings.get slot)
      (source_not_collinear saved source (cornerBaseDirection_ne_zero curve slot))

namespace CornerHits

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}

/-- The same exact slot check decides whether a supplied clock is that slot's positive ray hit. -/
def atClock (hits : CornerHits saved source) (slot : Fin 4) (time : Rational) :
    Decidable (CornerHit saved source slot time) :=
  match hits.get slot with
  | .inr excluded => .isFalse (excluded time)
  | .inl actual =>
      if same : time = actual.val then
        .isTrue (same.symm ▸ actual.property.1)
      else
        .isFalse (fun hit => same (actual.property.2 time hit))

/-- Read the original rational subdivision endpoint of a retained slot hit. -/
private def endpoint (hits : CornerHits saved source) (slot : Fin 4) : Option Subdivision.Endpoint :=
  match hits.get slot with
  | .inl actual => some (cornerClockEndpoint saved source slot actual.property.1)
  | .inr _ => none

/-- Materialize the distinct clock schedule in increasing order while retaining the original slot table. -/
def targets (hits : CornerHits saved source) : List Subdivision.Endpoint :=
  List.Sort.RationalKey.Basic.sort Subdivision.Endpoint.parameter
    ((List.ofFn (fun slot : Fin 4 => endpoint hits slot)).filterMap id)

/-- Different scheduled clocks are strictly increasing in the actual traversal order. -/
theorem targets_ordered (hits : CornerHits saved source) :
    (targets hits).Pairwise (fun first last => first.parameter < last.parameter) :=
  List.Sort.RationalKey.Basic.pairwise_sort _ _

/-- Every exact hit clock in any original corner slot occurs in the sorted schedule. -/
theorem target_clock (hits : CornerHits saved source) (slot : Fin 4) (time : Rational)
    (hit : CornerHit saved source slot time) :
    time ∈ (targets hits).map Subdivision.Endpoint.parameter := by
  match checked : hits.get slot with
  | .inr rejected => exact (rejected time hit).elim
  | .inl retainedHit =>
      let endpt := cornerClockEndpoint saved source slot retainedHit.property.1
      have read : endpoint hits slot = some endpt := by
        unfold endpoint
        rw [checked]
      have listed : some endpt ∈ List.ofFn (fun slot : Fin 4 => endpoint hits slot) :=
        List.OfFn.Basic.mem_ofFn.mpr ⟨slot, read⟩
      have unsorted : endpt ∈ (List.ofFn (fun slot : Fin 4 => endpoint hits slot)).filterMap id :=
        List.FilterMap.mem_filterMap.mpr ⟨some endpt, listed, rfl⟩
      have existsKey : endpt.parameter ∈
          ((List.ofFn (fun slot : Fin 4 => endpoint hits slot)).filterMap id).map
            Subdivision.Endpoint.parameter := List.Map.mem_map.mpr ⟨endpt, unsorted, rfl⟩
      have covered := (List.Sort.RationalKey.Basic.keys_sort Subdivision.Endpoint.parameter _
        endpt.parameter).mpr existsKey
      have same : endpt.parameter = time :=
        (cornerClockEndpoint_parameter saved source slot retainedHit.property.1).trans
          (retainedHit.property.2 time hit).symm
      exact same ▸ covered

/-- Every retained scheduled endpoint keeps an exact hit in one original corner slot. -/
theorem target_hit (hits : CornerHits saved source) (target : Subdivision.Endpoint)
    (member : target ∈ targets hits) :
    ∃ slot : Fin 4, CornerHit saved source slot target.parameter := by
  have unsorted : target ∈ (List.ofFn (fun slot : Fin 4 => endpoint hits slot)).filterMap id :=
    List.Sort.RationalKey.Basic.mem_sort Subdivision.Endpoint.parameter member
  obtain ⟨selected, listed, read⟩ := List.FilterMap.mem_filterMap.mp unsorted
  obtain ⟨slot, origin⟩ := List.OfFn.Basic.mem_ofFn.mp listed
  have actual : endpoint hits slot = some target := origin.trans read
  match checked : hits.get slot with
  | .inr _ =>
      unfold endpoint at actual
      rw [checked] at actual
      nomatch actual
  | .inl hit =>
      unfold endpoint at actual
      rw [checked] at actual
      have equal := Option.some.inj actual
      have time : hit.val = target.parameter :=
        (cornerClockEndpoint_parameter saved source slot hit.property.1).symm.trans
          (congrArg Subdivision.Endpoint.parameter equal)
      exact ⟨slot, time ▸ hit.property.1⟩

end CornerHits

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
