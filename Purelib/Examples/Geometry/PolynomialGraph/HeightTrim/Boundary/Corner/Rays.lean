module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner.Sewn
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Comparison
-- Endpoint rays reduce the same actual slot assignments and previously checked formal jets.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Sewn
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Sewn
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Sewn
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Clock

/-! # The exact projective rays of the original capped height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin.Cases (finSix_cases)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

attribute [local irreducible] sewnDiskLayout

/-- The original normalized tangent representative at each true exterior slot time. -/
@[expose] public def sewnDiskReferenceRay (index : Fin 6) (time : Rational) : Point Rational :=
  if index = 0 then bottomRay
  else if index = 1 then ⟨-1, 0⟩
  else if index = 2 then ⟨0, -1⟩
  else if index = 3 then bottomRay
  else if index = 4 then Cap.ray saved.lower.interval.lower
  else levelRay (levelPoint (-saved.sewnDiskArcTime time))

/-- The exact positive scale of the retained jet relative to the original normalized ray. -/
@[expose] public def sewnDiskRayScale (index : Fin 6) (time : Rational) : Rational :=
  if index = 0 then 1 / 2
  else if index = 1 then 1 / 2
  else if index = 2 then 1
  else if index = 3 then saved.sewnDiskArcSpeed
  else if index = 4 then (saved.truncationCap 1).y / Cap.cutTime saved.lower.interval.lower
  else saved.sewnDiskArcSpeed * (2 / (-saved.sewnDiskArcTime time))

/-- The original quotient arc's exact direction is a positive multiple of the original height-level ray. -/
private theorem arcRay (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskArcCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    let x := -saved.sewnDiskArcTime time
    let ray := levelRay (levelPoint x)
    let scale := saved.sewnDiskArcSpeed * (2 / x)
    jet.first.tangent time = ⟨scale * ray.x, scale * ray.y⟩ := by
  let t := saved.sewnDiskArcTime time
  let x := -t
  let ray := levelRay (levelPoint x)
  let scale := saved.sewnDiskArcSpeed * (2 / x)
  have timeNegative : t < 0 := saved.sewnDiskArcTime_negative after
  have xPositive : 0 < x := Arithmetic.neg_lt_neg_direct timeNegative
  have horizontal : (2 / x) * ray.x = -1 := by
    change (2 / x) * -(x / 2) = -1
    have cancel := Fraction.Field.div_mul_cancel_of_ne 2 x xPositive.ne'
    calc
      _ = -((2 / x) * x) / 2 := by
        simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rw [cancel]; decide +kernel
  have vertical : (2 / x) * ray.y = -(1 / t ^ 3) := by
    change (2 / x) * (1 + ((1 / 2) / (x * x) - 1)) = -(1 / t ^ 3)
    rw [show (1 : Rational) + ((1 / 2) / (x * x) - 1) = (1 / 2) / (x * x) by ring1]
    have cube : t ^ 3 = -(x ^ 3) := by dsimp only [x]; ring1
    rw [cube]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    rw [show ((-(x ^ 3) : Rational)⁻¹) = -((x ^ 3)⁻¹) from Fraction.Field.inv_neg_direct (x ^ 3),
      Fraction.Field.inv_pow_direct]
    have constant : (2 : Rational) * 2⁻¹ = 1 := by decide +kernel
    calc
      _ = (2 * (2 : Rational)⁻¹) * (x⁻¹) ^ 3 := by ring1
      _ = _ := by rw [constant]; ring1
  have jets := (saved.sewnDiskArc_jets proper jet time before after).1
  change jet.first.tangent time =
    Arc.velocity.tangent t * (⟨saved.sewnDiskArcSpeed, 0⟩ : Canonical) at jets
  rw [Arc.tangent timeNegative] at jets
  refine jets.trans ?_
  change (⟨-1, -(1 / t ^ 3)⟩ : Canonical) * ⟨saved.sewnDiskArcSpeed, 0⟩ = ⟨scale * ray.x, scale * ray.y⟩
  apply Purelib.Data.Gaussian.Basic.ext
  · dsimp only [Purelib.Data.Gaussian.Basic.mul_re, scale]
    rw [show saved.sewnDiskArcSpeed * (2 / x) * ray.x = saved.sewnDiskArcSpeed * ((2 / x) * ray.x) by ring1,
      horizontal]
    ring1
  · dsimp only [Purelib.Data.Gaussian.Basic.mul_im, scale]
    rw [show saved.sewnDiskArcSpeed * (2 / x) * ray.y = saved.sewnDiskArcSpeed * ((2 / x) * ray.y) by ring1,
      vertical]
    ring1

include proper in
/-- All six original slot clocks have positive speed in their chosen original ray direction. -/
public theorem sewnDiskRayScale_positive (index : Fin 6) (time : Rational) (after : time ≤ 1) :
    0 < saved.sewnDiskRayScale index time := by
  have arc : 0 < saved.sewnDiskArcSpeed := Arithmetic.sub_pos_direct proper
  rcases finSix_cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · change (0 : Rational) < 1 / 2
    decide +kernel
  · change (0 : Rational) < 1 / 2
    decide +kernel
  · change (0 : Rational) < 1
    decide +kernel
  · exact arc
  · exact (saved.capVelocity_eq).1
  · change 0 < saved.sewnDiskArcSpeed * (2 / (-saved.sewnDiskArcTime time))
    exact Arithmetic.mul_pos_direct arc (Field.div_pos_direct (by decide +kernel)
      (Arithmetic.neg_lt_neg_direct (saved.sewnDiskArcTime_negative after)))

/-- The actual retained jets read the same oriented projective rays at every original slot time. -/
public theorem sewnDiskRay_eq
    (jets : Sewing.BoundaryJets (saved.sewnDiskPreparation proper) (saved.sewnDiskRegion proper).accepted)
    (index : Fin 6) (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    let jet := jets.edges.get (saved.sewnDiskSlot proper index)
    let ray := saved.sewnDiskReferenceRay index time
    let scale := saved.sewnDiskRayScale index time
    jet.first.tangent time = ⟨scale * ray.x, scale * ray.y⟩ := by
  dsimp only
  have straight (i : Fin 6) (side : StraightSide)
      (same : saved.sewnDiskSlot proper i = side.slot saved proper) :
      let jet := jets.edges.get (saved.sewnDiskSlot proper i)
      jet.first.tangent time =
        ⟨(side.finish saved).x - side.start.x, (side.finish saved).y - side.start.y⟩ := by
    rw [same]
    exact (side.jets_eq saved proper _ time before after).1
  rcases finSix_cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (straight 0 .bottomLeft (Fin.ext rfl)).trans (by
      change (⟨(1 / 2) - 0, 0 - 0⟩ : Canonical) = ⟨(1 / 2) * 1, (1 / 2) * 0⟩
      decide +kernel)
  · exact (straight 1 .top (Fin.ext rfl)).trans (by
      change (⟨0 - (1 / 2), 1 - 1⟩ : Canonical) = ⟨(1 / 2) * (-1), (1 / 2) * 0⟩
      decide +kernel)
  · exact (straight 2 .left (Fin.ext rfl)).trans (by
      change (⟨0 - 0, 0 - 1⟩ : Canonical) = ⟨1 * 0, 1 * (-1)⟩
      decide +kernel)
  · exact (straight 3 .bottomRight (Fin.ext rfl)).trans (by
      change (⟨saved.lower.interval.lower - 1 / 2, 0 - 0⟩ : Canonical) =
        ⟨saved.sewnDiskArcSpeed * 1, saved.sewnDiskArcSpeed * 0⟩
      apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [sewnDiskArcSpeed] <;> ring1)
  · have same : saved.sewnDiskSlot proper 4 = saved.sewnDiskCapSlot proper := Fin.ext rfl
    rw [same]
    have jet := saved.sewnDiskCap_velocity proper (jets.edges.get (saved.sewnDiskCapSlot proper))
      time before after
    let factor := (saved.truncationCap 1).y / Cap.cutTime saved.lower.interval.lower
    let ray := Cap.ray saved.lower.interval.lower
    change _ = (⟨factor * ray.x, factor * ray.y⟩ : Canonical)
    exact jet.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (saved.capVelocity_eq).2)
  · have same : saved.sewnDiskSlot proper 5 = saved.sewnDiskArcSlot proper := Fin.ext rfl
    rw [same]
    exact saved.arcRay proper (jets.edges.get (saved.sewnDiskArcSlot proper)) time before after

/-- The original corner has exactly the two positively scaled original incoming and outgoing representatives. -/
public theorem sewnDiskCornerRays_eq
    (jets : Sewing.BoundaryJets (saved.sewnDiskPreparation proper) (saved.sewnDiskRegion proper).accepted)
    (index : Fin 6) :
    let first := saved.sewnDiskReferenceRay index 1
    let last := saved.sewnDiskReferenceRay (sewnDiskNext index) 0
    let initial := saved.sewnDiskRayScale index 1
    let terminal := saved.sewnDiskRayScale (sewnDiskNext index) 0
    jets.incomingRay (saved.sewnDiskSlot proper index) = ⟨initial * first.x, initial * first.y⟩ ∧
      jets.outgoingRay (saved.sewnDiskSlot proper index) = ⟨terminal * last.x, terminal * last.y⟩ := by
  dsimp only
  constructor
  · exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
      (saved.sewnDiskRay_eq proper jets index 1 (by decide +kernel) le_rfl)
  · unfold Sewing.BoundaryJets.outgoingRay
    rw [saved.sewnDiskSlot_next proper jets index]
    exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
      (saved.sewnDiskRay_eq proper jets (sewnDiskNext index) 0 le_rfl (by decide +kernel))

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
