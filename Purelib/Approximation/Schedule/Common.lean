module

public import Init.Prelude
public import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

public section

/-!
# Finite Gauss--Manin continuation for the Legendre family

Finite root and homology continuation along an open parameter path produces
endpoint periods by the *dual* (transposed) homology action on actual
target-fibre programs.  It does not equate periods on different Legendre
curves.  Shrinking comparisons remain available below as a generic way to
prove that two refinement programs name the same value, without attaching
that stronger statement to changing-fibre continuation.
-/

namespace Purelib.Approximation.Schedule.Common

set_option genInjectivity false in
/-- A deterministic monotone stage stream meeting every requested floor. -/
structure ScheduleStream where
  /-- The stage selected for each request. -/ index : Nat → Nat
  /-- The selected stage meets the requested floor. -/ ge : ∀ request, request ≤ index request
  /-- Selected stages increase monotonically with requests. -/ mono :
    ∀ {first second}, first ≤ second → index first ≤ index second

set_option genInjectivity false in
/-- A deterministic common finite schedule. Every request is advanced to explicit source, target, and comparison
indices, and each index stream is monotone. -/
structure CommonSchedule where
  /-- The monotone source stage stream. -/ source : ScheduleStream
  /-- The monotone target stage stream. -/ target : ScheduleStream
  /-- The monotone comparison stage stream. -/ comparison : ScheduleStream

constructive_injectivity CommonSchedule

namespace CommonSchedule

open Purelib.Data.Nat

/-- The source stage selected for each request. -/
abbrev sourceIndex (schedule : CommonSchedule) : Nat → Nat := schedule.source.index

/-- The target stage selected for each request. -/
abbrev targetIndex (schedule : CommonSchedule) : Nat → Nat := schedule.target.index

/-- The comparison stage selected for each request. -/
abbrev comparisonIndex (schedule : CommonSchedule) : Nat → Nat := schedule.comparison.index

/-- The selected source stage meets the requested floor. -/
theorem source_ge (schedule : CommonSchedule) (request : Nat) :
    request ≤ schedule.sourceIndex request :=
  schedule.source.ge request

/-- The selected target stage meets the requested floor. -/
theorem target_ge (schedule : CommonSchedule) (request : Nat) :
    request ≤ schedule.targetIndex request :=
  schedule.target.ge request

/-- The selected comparison stage meets the requested floor. -/
theorem comparison_ge (schedule : CommonSchedule) (request : Nat) :
    request ≤ schedule.comparisonIndex request :=
  schedule.comparison.ge request

/-- Source stages increase monotonically with requests. -/
theorem source_mono (schedule : CommonSchedule) {first second : Nat} (order : first ≤ second) :
    schedule.sourceIndex first ≤ schedule.sourceIndex second :=
  schedule.source.mono order

/-- Target stages increase monotonically with requests. -/
theorem target_mono (schedule : CommonSchedule) {first second : Nat} (order : first ≤ second) :
    schedule.targetIndex first ≤ schedule.targetIndex second :=
  schedule.target.mono order

/-- Comparison stages increase monotonically with requests. -/
theorem comparison_mono (schedule : CommonSchedule) {first second : Nat} (order : first ≤ second) :
    schedule.comparisonIndex first ≤ schedule.comparisonIndex second :=
  schedule.comparison.mono order

/-- Advance both retained schedules to their coordinatewise maximum.

Each selected stream remains monotone and meets both original floors. The
original schedules remain available to transport their cached comparisons
to these later indices. -/
@[expose] def join (left right : CommonSchedule) : CommonSchedule where
  source :=
    { index := fun request => max (left.sourceIndex request) (right.sourceIndex request)
      ge := fun request => Nat.le_trans (left.source_ge request) (Order.le_max_left _ _)
      mono := fun order => Order.max_le_max (left.source_mono order) (right.source_mono order) }
  target :=
    { index := fun request => max (left.targetIndex request) (right.targetIndex request)
      ge := fun request => Nat.le_trans (left.target_ge request) (Order.le_max_left _ _)
      mono := fun order => Order.max_le_max (left.target_mono order) (right.target_mono order) }
  comparison :=
    { index := fun request => max (left.comparisonIndex request) (right.comparisonIndex request)
      ge := fun request => Nat.le_trans (left.comparison_ge request) (Order.le_max_left _ _)
      mono := fun order => Order.max_le_max (left.comparison_mono order) (right.comparison_mono order) }

/-- The joined target stream is at least the first original target stream. -/
theorem target_le_join_left (left right : CommonSchedule) (request : Nat) :
    left.targetIndex request ≤ (left.join right).targetIndex request := Order.le_max_left _ _

/-- The joined target stream is at least the second original target stream. -/
theorem target_le_join_right (left right : CommonSchedule) (request : Nat) :
    right.targetIndex request ≤ (left.join right).targetIndex request := Order.le_max_right _ _

/-- The joined comparison stream is at least the first original comparison stream. -/
theorem comparison_le_join_left (left right : CommonSchedule) (request : Nat) :
    left.comparisonIndex request ≤ (left.join right).comparisonIndex request := Order.le_max_left _ _

/-- The joined comparison stream is at least the second original comparison stream. -/
theorem comparison_le_join_right (left right : CommonSchedule) (request : Nat) :
    right.comparisonIndex request ≤ (left.join right).comparisonIndex request := Order.le_max_right _ _

open Purelib
/-- The request itself is a deterministic common schedule. -/
@[expose] def identity : Approximation.Schedule.Common.CommonSchedule where
  source :=
    { index := id
      ge := fun request => Nat.le_refl request
      mono := fun order => order }
  target :=
    { index := id
      ge := fun request => Nat.le_refl request
      mono := fun order => order }
  comparison :=
    { index := id
      ge := fun request => Nat.le_refl request
      mono := fun order => order }

/-- The identity schedule selects the requested source stage. -/
@[simp] theorem identity_sourceIndex (request : Nat) :
    Approximation.Schedule.Common.CommonSchedule.identity.sourceIndex request = request := rfl

/-- The identity schedule selects the requested target stage. -/
@[simp] theorem identity_targetIndex (request : Nat) :
    Approximation.Schedule.Common.CommonSchedule.identity.targetIndex request = request := rfl

/-- The identity schedule selects the requested comparison stage. -/
@[simp] theorem identity_comparisonIndex (request : Nat) :
    Approximation.Schedule.Common.CommonSchedule.identity.comparisonIndex request = request := rfl

end CommonSchedule
end Purelib.Approximation.Schedule.Common

end
