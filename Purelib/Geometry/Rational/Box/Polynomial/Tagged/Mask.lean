module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field

/-! # Source masks on retained mesh observations -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List

/-- The masked reading at the same tag uses either its original value or zero. -/
@[expose] def Sample.mask {source : Canonical → Rational}
    (sample : Sample source) (active : Canonical → Prop) [∀ point, Decidable (active point)] :
    Sample (fun point => if active point then source point else 0) :=
  ⟨sample.box, sample.tag, sample.weight, sample.weight_eq,
    if active sample.tag.point then sample.value else 0, by rw [sample.value_eq]⟩

/-- Every original mesh leaf and its masked sample occupy the same position in the word. -/
theorem samples_mask {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (active : Canonical → Prop) [∀ point, Decidable (active point)] :
    (mesh.samples source).map (fun sample => sample.mask active) =
      mesh.samples (fun point => if active point then source point else 0) := by
  induction mesh with
  | leaf tag => rfl
  | vertical _ _ left right leftIH rightIH =>
    change ((left.samples source ++ right.samples source).map _) = _
    rw [Map.map_append, leftIH, rightIH]
    rfl
  | horizontal _ _ lower upper lowerIH upperIH =>
    change ((lower.samples source ++ upper.samples source).map _) = _
    rw [Map.map_append, lowerIH, upperIH]
    rfl

/-- Apply a point mask to the original cached tagged samples of an observation.

The mesh, ordered tags and content weights are retained. Selected readings
reuse the cached source values and the other readings contribute zero.
-/
@[expose] def Observation.mask {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (active : Canonical → Prop) [∀ point, Decidable (active point)] :
    Observation mesh (fun point => if active point then source point else 0) :=
  let masked := observation.samples.map (fun sample => sample.mask active)
  ⟨masked, (congrArg (List.map fun sample => sample.mask active) observation.samples_eq).trans
    (samples_mask mesh source active), (masked.map Sample.weighted).sum, rfl⟩

/-- The masked total sums precisely the selected original signed sample contributions. -/
theorem Observation.mask_total {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (active : Canonical → Prop) [∀ point, Decidable (active point)] :
    (observation.mask active).total =
      ((observation.samples.filter fun sample => decide (active sample.tag.point)).map Sample.weighted).sum := by
  unfold mask
  dsimp only
  induction observation.samples with
  | nil => rfl
  | cons sample tail ih =>
    change ((if active sample.tag.point then sample.value else 0) * sample.weight) +
      ((tail.map (fun sample => sample.mask active)).map Sample.weighted).sum =
        (((sample :: tail).filter fun item => decide (active item.tag.point)).map Sample.weighted).sum
    rw [Filter.filter_cons (fun item : Sample source => decide (active item.tag.point)), ih]
    by_cases selected : active sample.tag.point
    · rw [ite_eq_left selected, decide_eq_true selected]
      rfl
    · rw [ite_eq_right selected, decide_eq_false selected, Field.zero_mul_direct, Field.zero_add]
      rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
