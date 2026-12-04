module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Data.List.Map

/-! # Change of point source for an original tagged observation -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Read the same saved sample as an equivalent source, preserving its cached data. -/
private def Sample.congrSource {first last : Canonical → Rational} (sample : Sample first)
    (same : ∀ point, first point = last point) : Sample last :=
  ⟨sample.box, sample.tag, sample.weight, sample.weight_eq, sample.value,
    sample.value_eq.trans (same sample.tag.point)⟩

/-- All original leaves read the equivalent point source in the same order. -/
private theorem samples_congrSource {box : Box} (mesh : Mesh box) {first last : Canonical → Rational}
    (same : ∀ point, first point = last point) :
    ((mesh.samples first).map fun sample => sample.congrSource same) = mesh.samples last := by
  induction mesh with
  | leaf tag =>
    have equal (value : Rational) (read : value = last tag.point) :
        ([⟨_, tag, Box.Content.boxContent _, rfl, value, read⟩] : List (Sample last)) =
          [⟨_, tag, Box.Content.boxContent _, rfl, last tag.point, rfl⟩] := by
      cases read
      rfl
    exact equal _ (same tag.point)
  | vertical _ _ left right leftIH rightIH =>
    change ((left.samples first ++ right.samples first).map (fun sample => sample.congrSource same)) = _
    rw [Purelib.Data.List.Map.map_append, leftIH, rightIH]
    rfl
  | horizontal _ _ lower upper lowerIH upperIH =>
    change ((lower.samples first ++ upper.samples first).map (fun sample => sample.congrSource same)) = _
    rw [Purelib.Data.List.Map.map_append, lowerIH, upperIH]
    rfl

/-- Adopt the original cached observation for a pointwise equal source.

The original boxes, tags, weights, values and signed total are reused.
Only the source readback proofs change.
-/
def Observation.congrSource {box : Box} {mesh : Mesh box} {first last : Canonical → Rational}
    (original : Observation mesh first) (same : ∀ point, first point = last point) :
    Observation mesh last :=
  let entries := original.samples.map fun sample => sample.congrSource same
  let ordered := (congrArg (List.map fun sample => sample.congrSource same) original.samples_eq).trans
    (samples_congrSource mesh same)
  ⟨entries, ordered, original.total, original.total_eq.trans (by
    change _ = ((original.samples.map fun sample => sample.congrSource same).map Sample.weighted).sum
    rw [Purelib.Data.List.Map.map_map]
    rfl)⟩

/-- The adopted observation retains the exact original signed total. -/
theorem Observation.congrSource_total {box : Box} {mesh : Mesh box} {first last : Canonical → Rational}
    (original : Observation mesh first) (same : ∀ point, first point = last point) :
    (original.congrSource same).total = original.total := by rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
