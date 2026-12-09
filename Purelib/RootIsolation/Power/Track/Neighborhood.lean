module

public import Purelib.RootIsolation.Power.Track.Continuation
public import Purelib.RootIsolation.Power.Track.Comparison
public import Purelib.RootIsolation.Power.Isolation
public import Purelib.RootIsolation.Progressive.Chamber.Frame
public import Purelib.RootIsolation.Owner.Family.Transport
public import Purelib.RootIsolation.Owner.Local.Track
public import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Process.Sampling
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian

/-!
# Local power-sheet continuation on a computed polynomial neighborhood

The original observation supplies cached polynomial variation on its own
ambient box. A positive radius computed from that cache and the original
root owner's boundary clearance keeps every parameter displacement small
enough for finite Rouché continuation of the same root occurrence.
-/

public section

namespace Purelib.RootIsolation.Power.Track

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Data.Gaussian.Basic.Canonical

set_option genInjectivity false in
/-- A positive polynomial-coordinate neighborhood carrying one original power-root track.

The original observation and source track remain parameters of the object.
The retained radius fits both the observation's nonzero-evaluation region
and the source owner's boundary-clearance variation request.
-/
structure Neighborhood
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat.Positive.RootDegree) {count : Nat}
    (site : ObservationNeighborhood polynomial count) {ambient : Box}
    (track : Power.Track (polynomial.eval site.center) degree ambient) where
  /-- The original displayed root degree is at least two. -/
  degreeAtLeastTwo : 2 ≤ degree.value
  /-- The retained coordinate radius. -/
  radius : Fraction.Rational
  /-- The coordinate radius is strictly positive. -/
  radius_positive : 0 < radius
  /-- The retained radius stays inside the original observation's nonzero region. -/
  radius_observation : radius ≤ site.radius
  /-- The retained radius pays the original owner-clearance variation request. -/
  radius_movement : radius ≤ variationRadius track.initial.clearance.bound site.denominatorSlope

constructive_injectivity Neighborhood

namespace Neighborhood

/-- The original ambient box and winding track realizing one local polynomial sheet.

The dependent pairs retain the exact original track and its neighborhood,
including its original ambient index and source observation.
-/
abbrev Realization (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat.Positive.RootDegree) {count : Nat} (site : ObservationNeighborhood polynomial count) :=
  (ambient : Box) × (track : Power.Track (polynomial.eval site.center) degree ambient) ×
    Neighborhood polynomial degree site track

variable {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}

/-- Compute a positive coordinate neighborhood from the retained observation and original winding track. -/
@[expose] def ofTrack (site : ObservationNeighborhood polynomial count)
    (track : Power.Track (polynomial.eval site.center) degree ambient) (degreeAtLeastTwo : 2 ≤ degree.value) :
    Neighborhood polynomial degree site track :=
  let radius := min site.radius (variationRadius track.initial.clearance.bound site.denominatorSlope)
  { degreeAtLeastTwo := degreeAtLeastTwo
    radius := radius
    radius_positive := Fraction.Order.Basic.lt_min site.radius_positive
      (variationRadius_positive track.initial.clearance.positive site.denominatorSlope_positive.le)
    radius_observation := Fraction.Order.Basic.min_le_left _ _
    radius_movement := Fraction.Order.Basic.min_le_right _ _ }

/-- Realize supplied original winding tracks on their same polynomial observation without rebuilding their sources.

Each actual ambient and complete track are retained as values. Only the
original positive neighborhood radius is constructed at the given index.
-/
@[expose] def realizeTracks
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {count : Nat}
    (site : ObservationNeighborhood polynomial count) (degree : Nat.Positive.RootDegree)
    (sources : Fin degree.value →
      (ambient : Box) × Power.Track (polynomial.eval site.center) degree ambient)
    (degreeAtLeastTwo : 2 ≤ degree.value) : Fin degree.value → Realization polynomial degree site :=
  fun sheet =>
    let source := sources sheet
    ⟨source.1, source.2, Neighborhood.ofTrack site source.2 degreeAtLeastTwo⟩

/-- Realization from supplied tracks retains that exact actual ambient and complete winding track at each index. -/
theorem realizeTracks_source
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {count : Nat}
    (site : ObservationNeighborhood polynomial count) (degree : Nat.Positive.RootDegree)
    (sources : Fin degree.value →
      (ambient : Box) × Power.Track (polynomial.eval site.center) degree ambient)
    (degreeAtLeastTwo : 2 ≤ degree.value) (sheet : Fin degree.value) :
    (⟨(realizeTracks site degree sources degreeAtLeastTwo sheet).1,
      (realizeTracks site degree sources degreeAtLeastTwo sheet).2.1⟩ :
        (ambient : Box) × Power.Track (polynomial.eval site.center) degree ambient) = sources sheet := by rfl

/-- Construct a local neighborhood realization for every owner in the supplied original power-fibre frame.

Polynomial and count equalities reindex the same original complete owner
family. Its squarefree data and one elimination certificate are retained
outside the entry-producing function together with the original observation.
-/
@[expose] def realizeFrame
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {count : Nat}
    (site : ObservationNeighborhood polynomial count) (degree : Nat.Positive.RootDegree)
    (frame : Progressive.Chamber.Frame.ChamberFrame)
    (polynomialSame : frame.polynomial = Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
    (countSame : frame.degree = degree.value) : Fin degree.value → Realization polynomial degree site :=
  let owners := Owner.Family.Transport.castOwnerFamilyFull polynomialSame countSame frame.chamber.owners
  let squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate
      (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree) :=
    polynomialSame ▸ frame.chamber.squarefree
  have degreeAtLeastTwo : 2 ≤ degree.value := countSame ▸ frame.chamber.degreeAtLeastTwo
  have degreeBound : 2 ≤ (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree).natDegree := by
    rw [Polynomial.Power.Gaussian.rootPolynomial_degree]
    exact degreeAtLeastTwo
  let input : FTA.Squarefree.Input
      (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree) := ⟨squarefree, degreeBound⟩
  let elimination := input.elimination
  fun sheet =>
    let owner := owners.owner sheet
    let track := RootIsolation.Track.Newton.Build.ofInitial degreeBound squarefree elimination owner.initialState
    ⟨owner.box, track, Neighborhood.ofTrack site track degreeAtLeastTwo⟩

/-- The actual centered coordinate box of the retained positive-radius neighborhood. -/
@[expose] def box (neighborhood : Neighborhood polynomial degree site track) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox site.center neighborhood.radius neighborhood.radius_positive.le

/-- The retained centered coordinate box is proper. -/
theorem box_proper (neighborhood : Neighborhood polynomial degree site track) : neighborhood.box.Proper :=
  centeredBox_proper site.center neighborhood.radius_positive

/-- The original observation center lies inside the same neighborhood box. -/
theorem center_inside (neighborhood : Neighborhood polynomial degree site track) :
    neighborhood.box.Contains site.center := centeredBox_center site.center neighborhood.radius_positive.le

/-- Every neighborhood coordinate stays in the original polynomial observation ambient. -/
theorem box_refines (neighborhood : Neighborhood polynomial degree site track) :
    neighborhood.box.Refines site.ambient :=
  site.box_refines neighborhood.radius_positive.le neighborhood.radius_observation

/-- Every neighborhood radicand retains the original positive quarter-center quadrance floor. -/
theorem parameter_lower (neighborhood : Neighborhood polynomial degree site track)
    {point : Gaussian.Basic.Canonical} (inside : neighborhood.box.Contains point) :
    site.denominatorValue / 4 ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point) := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  exact site.denominator_lower neighborhood.radius_positive.le neighborhood.radius_observation inside

/-- Every coordinate in the retained neighborhood has a nonzero polynomial value. -/
theorem parameter_nonzero (neighborhood : Neighborhood polynomial degree site track)
    {point : Gaussian.Basic.Canonical} (inside : neighborhood.box.Contains point) : polynomial.eval point ≠ 0 := by
  intro zero
  have lower := neighborhood.parameter_lower inside
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
  exact (Fraction.Order.Field.div_pos_direct site.denominatorValue_positive
    (show (0 : Fraction.Rational) < 4 by decide)).not_ge lower

/-- Every neighborhood parameter displacement is smaller than the original root-owner boundary clearance.

The original polynomial Lipschitz cache and the same centered box diagonal
pay one quarter of the retained positive clearance bound.
-/
theorem movement_small (neighborhood : Neighborhood polynomial degree site track)
    {point : Gaussian.Basic.Canonical} (inside : neighborhood.box.Contains point) :
    Gaussian.Norm.Basic.normSq (polynomial.eval site.center - polynomial.eval point) <
      track.initial.clearance.bound := by
  have variation := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (neighborhood.box_refines.contains neighborhood.center_inside) (neighborhood.box_refines.contains inside)
  rw [← site.denominatorSlope_eq] at variation
  have distance := Box.normSq_sub_le_diagonalSq neighborhood.center_inside inside
  rw [box, Box.Square.Centered.BoxTransport.centeredBox_diagonalSq] at distance
  have movement := variation.trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance site.denominatorSlope_positive.le)
  have paid := variation_error_le_quarter site.denominatorSlope_positive.le
    neighborhood.radius_positive.le neighborhood.radius_movement
  have quarterSmall : track.initial.clearance.bound / 4 < track.initial.clearance.bound := by
    have strict := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct
      track.initial.clearance.positive (show (1 / 4 : Fraction.Rational) < 1 by decide)
    simpa only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.mul_one_direct] using strict
  exact (movement.trans paid).trans_lt quarterSmall

/-- Continue the original root occurrence to a displayed coordinate in its retained neighborhood.

The nonzero target builds one squarefree power-polynomial input and one
elimination certificate. The finite continuation uses those retained data
with the actual computed movement certificate.
-/
@[expose] def targetTrack (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point) :
    Power.Track (polynomial.eval point) degree (Continuation.commonAmbient track.initial (polynomial.eval point)) :=
  let input := Power.Isolation.isolationInput (neighborhood.parameter_nonzero inside) degree
    neighborhood.degreeAtLeastTwo
  let elimination := input.elimination
  Continuation.continuedTrack input elimination (.canonical elimination) track.initial
    (neighborhood.movement_small inside)

/-- Every continued neighborhood track begins strictly inside the original source occurrence. -/
theorem targetTrack_initial_strict (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point) :
    (neighborhood.targetTrack point inside).initial.box.StrictInterior track.initial.box :=
  Continuation.continuedTrack_initial_strict_source _ _ _ _ _

/-- The division-safe power-sheet value at an actual retained-neighborhood coordinate. -/
@[expose] def value (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point) : Name.Coherent.CoherentNamed :=
  root (neighborhood.parameter_nonzero inside) (neighborhood.targetTrack point inside)

/-- Apartness belongs to the exact same continued neighborhood value. -/
@[expose] def apart (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point) :
    Name.Basic.Named.Apart (neighborhood.value point inside).name :=
  rootApart (neighborhood.parameter_nonzero inside) (neighborhood.targetTrack point inside)

/-- The original continued sheet value satisfies its displayed power equation. -/
@[expose] def equation (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point) :
    NamedEquivalent (Name.Coherent.Power.positivePower (neighborhood.value point inside) (degree.value - 1)).name
      (Name.Basic.Named.exact (polynomial.eval point)) :=
  root_power (neighborhood.parameter_nonzero inside) (neighborhood.targetTrack point inside)

/-- Every possible continued sheet reading stays inside the original source occurrence's box.

The actual candidate belongs to the continued track's initial box, whose
retained strict-containment certificate places it inside the source owner.
-/
theorem value_possible_inside_source (neighborhood : Neighborhood polynomial degree site track)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point)
    (state : (neighborhood.value point inside).name.process.State) {candidate : Gaussian.Basic.Canonical}
    (possible : (neighborhood.value point inside).name.process.Possible state candidate) :
    track.initial.box.Contains candidate :=
  (Box.Refinement.StrictInterior.refines (neighborhood.targetTrack_initial_strict point inside)).contains
    (root_possible_inside_initial (neighborhood.parameter_nonzero inside)
      (neighborhood.targetTrack point inside) state possible)

/-- Separated original source occurrences remain operationally distinct throughout their common coordinate region.

Every compared candidate stays in its own original source box. The retained
positive source-box gap contradicts a finite comparison at its squared gap.
-/
theorem values_not_equivalent_of_source_separated
    {otherAmbient : Box} {otherTrack : Power.Track (polynomial.eval site.center) degree otherAmbient}
    (first : Neighborhood polynomial degree site track) (second : Neighborhood polynomial degree site otherTrack)
    (separated : track.initial.box.Separated otherTrack.initial.box)
    (point : Gaussian.Basic.Canonical) (firstInside : first.box.Contains point)
    (secondInside : second.box.Contains point) :
    NamedEquivalent (first.value point firstInside).name (second.value point secondInside).name → False := by
  intro equivalent
  let certificate := Box.separationCertificate separated
  let comparison := equivalent.compare 0 0 (certificate.gap ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct certificate.positive 2)
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  have firstContained := first.value_possible_inside_source point firstInside
    (Process.Sampling.stateAt (first.value point firstInside).name.process
      (first.value point firstInside).name.state comparison.leftIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  have secondContained := second.value_possible_inside_source point secondInside
    (Process.Sampling.stateAt (second.value point secondInside).name.process
      (second.value point secondInside).name.state comparison.rightIndex)
    (Process.Sampling.witnessAt_possible _ _ _)
  exact (not_lt_of_ge (certificate.lower firstContained secondContained)) close

/-- At the original center, the continued value agrees with the same retained source track's prepared root.

The actual target track starts strictly inside the original source owner.
The shared finite winding comparison identifies those two original root
names after their respective apartness preparations.
-/
@[expose] def center_equivalent (neighborhood : Neighborhood polynomial degree site track) :
    NamedEquivalent (root (neighborhood.parameter_nonzero neighborhood.center_inside) track).name
      (neighborhood.value site.center neighborhood.center_inside).name :=
  rootEquivalent_of_initial_strict (neighborhood.parameter_nonzero neighborhood.center_inside)
    neighborhood.degreeAtLeastTwo track (neighborhood.targetTrack site.center neighborhood.center_inside)
    (neighborhood.targetTrack_initial_strict site.center neighborhood.center_inside)

end Neighborhood

end Purelib.RootIsolation.Power.Track
