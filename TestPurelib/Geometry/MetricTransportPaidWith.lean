module

import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Producer-aware paid refinement preserves the supplied factory and ordered intervals. -/

namespace TestPurelib.Geometry.MetricTransportPaidWith

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Uniform
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {source : path.curve.Differential} {coefficient : Rational → Rational}
  {rotationFactory : Rational → Rational → RationalCurve} {normalizerFamily : Rational → RationalMap}
  {product : Word.Multiplication}

/-- Adopt an actual unit occurrence and its original domain evidence. -/
private def seed (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily) :=
  (⟨Word.Bank.ofUnit values product, Word.Bank.ofUnit_within values product⟩ :
    Word.Bank.Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) 0 1)

/-- Continue the supplied producer from a saved first stage and pay a finite request. -/
private def paid (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (factory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1) :=
  Word.Bank.refineForWith (Word.Bank.advanceWith (seed (product := product) values) factory 1) factory
    1 1 (by decide) (1 / 16) (by decide)

/-- The paid entries have the selected width from the original supplied seed. -/
private theorem paid_width
    (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (factory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1) :
    ∀ entry ∈ (paid (product := product) values factory).2.val.val.entries,
      entry.interval.finish - entry.interval.start =
        (1 / 2 : Rational) ^ (paid (product := product) values factory).1 := by
  intro entry member
  have same := (paid (product := product) values factory).seed_eq (seed values) rfl
  have retained := Eq.mp (congrArg (fun bank => entry ∈ bank.val.entries) same) member
  exact Word.Bank.advanceWith_width (seed values) factory (Word.Bank.ofUnit_width values product) _ entry retained

/-- Every actual paid occurrence has strictly positive interval length. -/
private theorem paid_proper
    (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (factory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1)
    (entry : Word.Entry scale path source coefficient rotationFactory normalizerFamily)
    (member : entry ∈ (paid (product := product) values factory).2.val.val.entries) :
    entry.interval.start < entry.interval.finish := by
  apply Arithmetic.lt_of_sub_pos_direct
  rw [paid_width values factory entry member]
  exact Arithmetic.pow_pos_direct (by decide) _

/-- Every subsequent producer-aware stage retains the original ordered unit chain. -/
private theorem paid_later_chain
    (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (factory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1) (later : Nat) :
    Interval.Chain 0 1 ((Word.Bank.advanceWith (paid (product := product) values factory).2.val
      factory later).val.entries.map Word.Entry.interval) := by
  have same := (paid (product := product) values factory).seed_eq (seed values) rfl
  rw [same, Word.Bank.advanceWith_add]
  exact Word.Bank.advanceWith_chain (seed values) factory 0 1 (Word.Bank.ofUnit_chain values product) _

/-- The supplied producer produces four ordered occurrences after two stages. -/
private theorem two_stage_intervals
    (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (factory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1) :
    (Word.Bank.advanceWith (seed (product := product) values) factory 2).val.entries.map Word.Entry.interval =
      let halves := Interval.splitAt Grid.unitInterval (Interval.midpoint Grid.unitInterval)
      let left := Interval.splitAt halves.1 (Interval.midpoint halves.1)
      let right := Interval.splitAt halves.2 (Interval.midpoint halves.2)
      [left.1, left.2, right.1, right.2] := by
  rfl

/-- Supply a producer that constructs values from the original indexed path at each midpoint. -/
private def pathFactory : Word.Bank.ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
    (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) 0 1 :=
  fun start _ _ => Step.Values.ofPath scale path source start coefficient rotationFactory (normalizerFamily start)

/-- The constructed producer participates in a paid bank and later ordered continuation. -/
private theorem pathFactory_paid_chain
    (values : Word.At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily) :
    Interval.Chain 0 1 ((Word.Bank.advanceWith
      (paid (product := product) values (pathFactory (path := path) (source := source))).2.val
      (pathFactory (path := path) (source := source)) 2).val.entries.map Word.Entry.interval) :=
  paid_later_chain values (pathFactory (path := path) (source := source)) 2

end TestPurelib.Geometry.MetricTransportPaidWith
