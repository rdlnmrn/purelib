module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Accuracy.Occurrences
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Accuracy selection from the two retained dyadic error contributions -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.ResidualCutoffs

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

/-- Choose the two actual grid cutoffs from a sum of dyadic error bounds.

The coefficient of the native error may use the actual auxiliary grid.
Each original finite observation retains its own residual. Both depth
selections use the same positive local absolute allowance.
-/
@[noinline] public def ofDyadicEnvelope (value : ∀ {grid clock}, Reading prepared ready grid clock → Rational)
    (radius periodRate : Rational) (nativeRate : Quadrature → Rational)
    (positive : 0 < radius) (periodNonnegative : 0 ≤ periodRate)
    (nativeNonnegative : ∀ grid, 0 ≤ nativeRate grid)
    (bound : ∀ grid clock (reading : Reading prepared ready grid clock),
      Fraction.abs (value reading) ≤ (1 / 2 : Rational) ^ grid.depth * periodRate +
        (1 / 2 : Rational) ^ clock.depth * nativeRate grid) :
    ResidualCutoffs (fun {_ _} reading => Fraction.abs (value reading) ≤ radius) := by
  let share := radius / 2
  let half : Rational := 1 / 2
  have halfNonnegative : 0 ≤ half := by decide +kernel
  have halfLess : half < 1 := by decide +kernel
  have sharePositive : 0 < share := Field.div_pos_direct positive (by decide +kernel)
  refine ⟨Depth.rateDepth half periodRate share, ?_⟩
  intro grid periodFine
  have periodPaid := Depth.rateDepth_tail halfNonnegative halfLess periodNonnegative sharePositive
    grid.depth periodFine
  let clockRate := nativeRate grid
  refine ⟨Depth.rateDepth half clockRate share, ?_⟩
  intro clock nativeFine reading
  have clockPaid := Depth.rateDepth_tail halfNonnegative halfLess (nativeNonnegative grid) sharePositive
    clock.depth nativeFine
  have shares : share + share = radius := by
    unfold share
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = radius * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
      _ = radius * 1 := congrArg (radius * ·) (Fraction.Field.mul_inv_cancel 2 (by decide +kernel))
      _ = radius := Fraction.Field.mul_one_direct _
  exact (bound grid clock reading).trans ((Arithmetic.add_le_add_direct periodPaid clockPaid).trans_eq shares)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.ResidualCutoffs
