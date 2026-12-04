module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Depth

/-! # Sufficient rational widths for transporting checked graph wall signs -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {outer chart : Box} {equation : Sparse Rational 3} {normal : Fin 3}

/-- A common maximum coordinate width bounds the original interpolation allowance on any partition.

The width charge uses the original enclosing box to bound the secant
coefficients. Each retained leaf contributes its own exact remainder.
-/
public theorem affineAllowance_le_of_width (equation : Sparse Rational 3) (partition : outer.Partition)
    {width : Rational} (nonnegative : 0 ≤ width)
    (widths : ∀ leaf : Fin partition.leaves.length, ∀ axis, ((partition.leaves.get leaf).axis axis).width ≤ width) :
    affineAllowance equation partition ≤ SectionVolume.widthCharge equation outer width :=
  affineAllowance_le equation partition (SectionVolume.widthCharge_nonnegative equation outer width) (fun leaf =>
    SectionVolume.interpolationAllowance_le (partition.leaf_refines (List.get_mem partition.leaves leaf))
      nonnegative (widths leaf))

/-- Compute a sufficient number of dyadic rounds from the exact two checked wall margins.

The enclosing box supplies the original polynomial coefficient and
width bounds. The smaller original wall margin pays the same
interpolation allowance on both walls.
-/
public def affineWallDepth (patch : Patch equation chart normal) (outer : Box) : Nat :=
  SectionVolume.sufficientDepth equation outer (min (patch.wallMargin false) (patch.wallMargin true))

/-- Any independent partition with sufficiently small original-coordinate widths preserves both graph wall signs.

The width hypothesis refers to the actual partition's leaves. The
allowance is the original retained maximum of their affine remainders.
-/
public theorem affineWalls_paid_of_round_widths (patch : Patch equation chart normal) (partition : outer.Partition)
    {rounds : Nat} (enough : patch.affineWallDepth outer ≤ rounds)
    (widths : ∀ leaf : Fin partition.leaves.length, ∀ axis,
      ((partition.leaves.get leaf).axis axis).width ≤ (1 / 2 : Rational) ^ rounds * (outer.axis axis).width) :
    ∀ positive, affineAllowance equation partition < patch.wallMargin positive := by
  let margin := min (patch.wallMargin false) (patch.wallMargin true)
  have positive : 0 < margin := Basic.lt_min (patch.wallMargin_pos false) (patch.wallMargin_pos true)
  let width := SectionVolume.sufficientWidth equation outer positive
  have paid : affineAllowance equation partition < margin :=
    (affineAllowance_le_of_width equation partition width.property.1 (fun leaf =>
      width.property.2.2 (partition.leaves.get leaf) enough (widths leaf))).trans_lt width.property.2.1
  intro side
  cases side
  · exact paid.trans_le (Basic.min_le_left _ _)
  · exact paid.trans_le (Basic.min_le_right _ _)

/-- The ordinary partition generated at the computed depth pays both original graph walls. -/
public theorem affineWalls_paid_at_depth (patch : Patch equation chart normal) (outer : Box) :
    let rounds := patch.affineWallDepth outer
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule rounds) outer
    ∀ positive, affineAllowance equation partition < patch.wallMargin positive := by
  intro rounds partition
  apply patch.affineWalls_paid_of_round_widths partition (Nat.le_refl rounds)
  intro leaf axis
  exact (Box.Partition.round_leaf_width rounds outer _ axis (List.get_mem partition.leaves leaf)).le

/-- The ordinary affine-wall checker accepts the original bisection at the selected depth. -/
public theorem inspectAffineWalls_ready_at_depth (patch : Patch equation chart normal) (outer : Box) :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule (patch.affineWallDepth outer)) outer
    patch.inspectAffineWalls partition = .ready (patch.affineWalls_paid_at_depth outer) := by
  intro partition
  exact patch.inspectAffineWalls_of_paid partition (patch.affineWalls_paid_at_depth outer)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
