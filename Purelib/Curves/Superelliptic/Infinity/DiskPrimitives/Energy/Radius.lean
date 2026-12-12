module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The physical disk charge on the original paid reciprocal square -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared} {retained : ReciprocalPreparation charts rows start}
  {widths : Option (List Rational)}

/-- Absolute coordinate displacement from zero is paid by the same rational half-width. -/
private theorem abs_zero_sub_le {value radius : Rational}
    (lower : 0 - radius ≤ value) (upper : value ≤ 0 + radius) : Rat.Fraction.abs (0 - value) ≤ radius := by
  have lo : -radius ≤ value := (show -radius = 0 - radius by ring1).trans_le lower
  have hi : value ≤ radius := upper.trans_eq (by ring1)
  have negative : -value ≤ radius := (Arithmetic.neg_le_neg_direct lo).trans_eq (by ring1)
  apply (congrArg Rat.Fraction.abs (show 0 - value = -value by ring1)).trans_le
  change max (-value) (-(-value)) ≤ radius
  exact Basic.max_le negative ((show -(-value) = value by ring1).trans_le hi)

/-- The original paid reciprocal square bounds the coordinate radius from the retained chart center. -/
public theorem OuterRadius.coordinateRadius_le (payment : OuterRadius retained widths)
    {point : Canonical} (inside : payment.box.Contains point) :
    Rat.Fraction.abs (charts.site.val.center - point).re + Rat.Fraction.abs (charts.site.val.center - point).im ≤
      2 * payment.inner.val := by
  have center : charts.site.val.center = 0 :=
    (congrArg ObservationNeighborhood.center charts.site.property).trans rfl
  let distance (origin : Canonical) :=
    Rat.Fraction.abs (origin - point).re + Rat.Fraction.abs (origin - point).im
  let radius := payment.inner.val
  have firstLower : 0 - radius ≤ point.re := inside.1
  have firstUpper : point.re ≤ 0 + radius := inside.2.1
  have lastLower : 0 - radius ≤ point.im := inside.2.2.1
  have lastUpper : point.im ≤ 0 + radius := inside.2.2.2
  have bound : distance 0 ≤ radius + radius := by
    simp only [distance, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    exact Arithmetic.add_le_add_direct (abs_zero_sub_le firstLower firstUpper) (abs_zero_sub_le lastLower lastUpper)
  exact (congrArg distance center).trans_le (bound.trans_eq (show radius + radius = 2 * radius by ring1))

namespace DiskRimPreparation

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- The actual mixed primitive's Lipschitz ceiling on its retained Model domain. -/
@[expose] public def primitiveLipschitzBound
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) : Rational :=
  denseLipschitzBound saved.2.2.1.1.val.primitive.value (retained.seed chart).domain

/-- The exact disk ceiling is positive on the same saved Model domain. -/
public theorem primitiveLipschitzBound_pos
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    0 < saved.primitiveLipschitzBound :=
  denseLipschitzBound_pos saved.2.2.1.1.val.primitive.value (retained.seed chart).domain

set_option cleanup.letToHave false in
/-- The original paid radius times the actual rim movement bounds the saved signed disk loss.

The source memberships are for the original observation clock of every
rim start. The materialized readbacks transfer them to the same cached
points used by the disk's signed energy.
-/
public theorem signedEnergyLoss_le_at_paid_radius
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (payment : OuterRadius retained widths)
    (paid : ∀ position, payment.box.Contains ((rim position).val.sample observationStage)) :
    saved.signedEnergyLoss ≤ saved.primitiveLipschitzBound * saved.rimLength * (2 * payment.inner.val) := by
  apply saved.signedEnergyLoss_le_of_radius
  intro face
  let position := Fin.cast disk.word_length face
  have pointRead : (saved.2.1.val face).val = (rim position).val.sample observationStage :=
    (congrArg Subtype.val (saved.2.1.property face)).trans
      (((saved.1.val face).read_eq observationStage).trans
        (congrArg (fun parameter : ChartParameter retained chart => parameter.val.sample observationStage)
          (saved.1.property face)))
  have inside : payment.box.Contains (saved.2.1.val face).val :=
    (congrArg payment.box.Contains pointRead).mpr (paid position)
  exact payment.coordinateRadius_le inside

end DiskRimPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
