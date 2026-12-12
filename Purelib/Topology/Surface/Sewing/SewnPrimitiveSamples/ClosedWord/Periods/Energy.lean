module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Periods
import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Energy

import Purelib.Integration.Surface.PreparedSurfaceCoercivity
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The original cached closed-cut periods and their signed pairing -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Data.Vector (map)
open Purelib.Data.Gaussian.Basic (Canonical mul_im)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Integration.Surface.PreparedSurfaceCoercivity (boundaryEnergy_sub_budget_le)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.LinearAlgebra.Gaussian.Energy (periodPairingEnergy)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

set_option cleanup.letToHave false in
/-- The signed area of the same cached chain rows yields the A/B pairing energy.

The original pivot positions are enumerated once in their saved order.
Each area term uses exactly the scalar periods read from those cached
rows and preserves the conjugate component supplied by the sewn sample.
-/
public theorem closedCutPeriodsOfRows_energy (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {reading : prepared.2.2.PrimitiveSample sample.energyValues}
    (rows : prepared.2.2.IncrementRows reading) :
    let periods := sample.closedCutPeriodsOfRows prepared rows
    periodPairingEnergy (map Prod.fst periods.val) (map Prod.snd periods.val) =
      (rows.area prepared.2.1).im / 2 := by
  intro periods
  apply rows.periodPairingEnergy_eq_area periods.val periods.property
  intro vertex
  have value := sample.energyValues_eq vertex
  exact value.trans (congrArg energyPrimitivePoint (congrArg PrimitivePoint.right value).symm)

set_option cleanup.letToHave false in
/-- The two separately paid closed-word errors transfer signed energy to the actual cached A/B pair.

The first allowance compares the original boundary to twice the normal
area. The second compares the same normal area to the area of the
actual signed chains. Both bounds read the same retained primitive sample.
-/
public theorem closedCutPeriodsOfRows_energy_lower (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {reading : prepared.2.2.PrimitiveSample sample.energyValues}
    (rows : prepared.2.2.IncrementRows reading)
    (loss : Rational) (nonnegative : 0 ≤ loss)
    (boundary : normSq (sample.boundaryArea - 2 * reading.normalArea.area) ≤ 4 * loss ^ 2)
    (handles : normSq (rows.area prepared.2.1 - reading.normalArea.area) ≤ loss ^ 2) :
    let periods := sample.closedCutPeriodsOfRows prepared rows
    sample.boundaryArea.im / 4 - loss ≤
      periodPairingEnergy (map Prod.fst periods.val) (map Prod.snd periods.val) := by
  intro periods
  let normal := reading.normalArea.area
  let actual := rows.area prepared.2.1
  have scaled : normSq (2 * normal - 2 * actual) ≤ 4 * loss ^ 2 := by
    rw [show 2 * normal - 2 * actual = (2 : Canonical) * (normal - actual) by ring1,
      normSq_mul, show normSq (2 : Canonical) = 4 by decide, normSq_sub_symm normal actual]
    exact mul_le_mul_of_nonneg_left_direct handles (by decide)
  have close : normSq (sample.boundaryArea - 2 * actual) ≤ (4 * loss) ^ 2 :=
    (normSq_sub_le_via sample.boundaryArea (2 * normal) (2 * actual)).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct boundary scaled) (by decide)).trans_eq (by ring1))
  have law := boundaryEnergy_sub_budget_le sample.boundaryArea (2 * actual) loss nonnegative close
  have signed : (2 * actual).im / 4 = actual.im / 2 := by
    rw [mul_im, show (2 : Canonical).re = (2 : Rational) by decide,
      show (2 : Canonical).im = (0 : Rational) by decide]
    rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
      Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    rw [show (2 : Rational)⁻¹ = 2 * (4 : Rational)⁻¹ by decide]
    ring1
  exact law.trans_eq (signed.trans (sample.closedCutPeriodsOfRows_energy prepared rows).symm)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
