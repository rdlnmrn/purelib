module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation.Transport
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Depth
public import Purelib.Geometry.Surfaces.Implicit.Volume

/-! # Sufficient subdivision widths after the original grid perturbation -/

namespace Purelib.Geometry.Surfaces.Implicit.GridPerturbation.Perturbed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3} {tolerance : Rational} {depth : Nat}
variable (grid : Perturbed (Box.Partition.bisect (Box.Partition.roundSchedule (depth + 1)) box) equation tolerance)

/-- The actual transported value-and-derivative check resolves when the original volume margin pays its width.

One extra complete round absorbs the perturbation. The tolerance stays
below one and the width of every source coordinate at the extra round.
The original equation or one of its original coordinate derivatives
must have the positive magnitude margin throughout the outer box.
-/
public theorem volume_resolved (unit : tolerance ≤ 1)
    (small : ∀ axis, tolerance ≤ (1 / 2 : Rational) ^ (depth + 1) * (box.axis axis).width)
    {margin : Rational} (positive : 0 < margin)
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      margin ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, margin ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    (enough : VolumeInspection.sufficientDepth equation box margin ≤ depth) :
    ∀ leaf : Fin grid.moved.partition.leaves.length,
      ((VolumeInspection.inspect equation grid.moved.partition).get leaf).Resolved :=
  VolumeInspection.inspect_resolved_of_widths equation box grid.moved.partition positive separated enough
    (grid.width_le_round unit small)

/-- A supplied margin paid by the transported vertex cache suffices at its corresponding finite depth. -/
public theorem sections_resolved_of_margin (unit : tolerance ≤ 1)
    (small : ∀ axis, tolerance ≤ (1 / 2 : Rational) ^ (depth + 1) * (box.axis axis).width)
    (fallback : Option (FaceValueRange.Fallback equation)) {margin : Rational}
    (positive : 0 < margin) (observed : margin ≤ grid.vertexMargin)
    (enough : SectionVolume.sufficientDepth equation box margin ≤ depth) :
    ∀ leaf, (grid.samples.inspectSections fallback).LeafResolved leaf := by
  rw [grid.samples.inspectSections_eq]
  exact SectionVolume.inspectWith_resolved_of_round_widths equation box grid.moved.partition
    grid.samples.readings fallback positive enough (grid.width_le_round unit small)
    (fun leaf index vertex => observed.trans (grid.margin_le_reading leaf index vertex))

/-- The cached tetrahedron checks resolve on the actual transported grid once its vertex margin pays the variation.

The exact samples used by the ordinary section checker are taken from
the retained transported grid. The positive observed vertex margin pays
both the quadratic interpolation and the directional clock variation.
-/
public theorem sections_resolved (unit : tolerance ≤ 1)
    (small : ∀ axis, tolerance ≤ (1 / 2 : Rational) ^ (depth + 1) * (box.axis axis).width)
    (fallback : Option (FaceValueRange.Fallback equation))
    (enough : SectionVolume.sufficientDepth equation box grid.vertexMargin ≤ depth) :
    ∀ leaf, (grid.samples.inspectSections fallback).LeafResolved leaf :=
  grid.sections_resolved_of_margin unit small fallback grid.margin_pos le_rfl enough

end Purelib.Geometry.Surfaces.Implicit.GridPerturbation.Perturbed
