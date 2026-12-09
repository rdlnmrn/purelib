module

public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
public import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Polynomial.Clearance.Box.Region

/-! # A uniform division floor for the original signed edge's geometric output -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry.Samples

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Gaussian.Norm.Basic (normSq)
open Mesh.Coordinates.QueryAt (UniformPayment)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {bank : EdgeBank mesh} {entry : Entry mesh.vertices} {member : entry ∈ bank.entries}
  {coordinates : Entry.Coordinates mesh entry} {sheet : Fin degree.value}
  {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1} {start : Nat}

/-- The same original region payment bounds every later reading of the retained edge sheet away from zero.

The actual edge occurrence supplies its original cell containment. The
retained signed output pays the same region's clipped positive lower
quadrance through its original curve residual at the supplied stage.
-/
public theorem uniform_value_lower (payment : UniformPayment clearance start)
    (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (stage : Nat) (later : payment.selection.stage ≤ stage) :
    payment.lower ≤ normSq (retained.geometric.sample stage) := by
  have radicand := clearance.lower (entry.point time) (point_inside bank entry member inside)
  have quarter := Fraction.Order.Field.divide_mono radicand (show (0 : Fraction.Rational) < 4 by decide)
  have target := payment.target_eq.trans_le quarter
  have residual := (retained.curve_residual stage).trans ((payment.selection.later_accurate later).le.trans target)
  have lower := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have clip := Fraction.Order.Basic.min_le_min (Fraction.Order.Basic.le_refl (1 : Fraction.Rational)) quarter
  exact (payment.lower_eq.trans_le clip).trans lower

/-- Read a division-safe tail of the actual edge output using the original uniform region payment.

A single paid residual floor and its original positive lower quadrance
apply to every stored edge clock, including either native orientation.
The tail retains the actual signed sample program for later comparison.
-/
public def uniformApartTail (payment : UniformPayment clearance start)
    (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    GeometricApproximation.ApartTail retained.geometric :=
  GeometricApproximation.ApartTail.ofLower retained.geometric payment.selection.stage
    payment.lower payment.lower_positive (fun stage =>
      uniform_value_lower payment retained _ (Nat.Order.le_max_left _ stage))

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry.Samples
