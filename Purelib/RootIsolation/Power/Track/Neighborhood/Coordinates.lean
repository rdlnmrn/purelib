module

public import Purelib.RootIsolation.Power.Track.Neighborhood
public import Purelib.RootIsolation.Track.Inverse
public import Purelib.RootIsolation.Track.Rebase
public import Purelib.RootIsolation.Track.Transport.Named
public import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
public import Purelib.Polynomial.Power.Gaussian.Translation
public import Purelib.Polynomial.Power.Gaussian.Squarefree
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Bezout
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original power-sheet coordinates on paid inverse neighborhoods

The original nonzero observation and power-root track determine one small
source occurrence with a retained derivative margin. A positive parameter
box pays both the original continuation neighborhood and the source's
constant-fibre target budget. Every coordinate uses that same original
inverse source and cached samples, including for infinity unit roots.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}

/-- The original source power polynomial has a computed derivative margin on the same track ambient. -/
@[expose] def sourceSeparation (neighborhood : Neighborhood polynomial degree site track) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree) ambient :=
  Dense.Gaussian.Derivative.Separation.Bezout.ofSquarefree
    (Power.Gaussian.Squarefree.squarefree
      (neighborhood.parameter_nonzero neighborhood.center_inside) degree) ambient

set_option genInjectivity false in
/-- A positive polynomial-coordinate box paying the original power-root inverse and continuation budgets.

The original neighborhood and source track remain indices. The small
inverse source is retained once, and the original refinement operation
continues from that same state. The parameter radius pays both original
coordinate neighborhoods and the exact constant-fibre target box.
-/
structure Coordinates (neighborhood : Neighborhood polynomial degree site track) where
  /-- The retained small inverse source belonging to the original power-root track. -/
  inverse : RootIsolation.Track.Inverse.Neighborhood track neighborhood.sourceSeparation
  /-- Continuation starts from the same retained source state using the original refinement program. -/
  continued : Neighborhood polynomial degree site (track.startingAt inverse.state)
  /-- The retained positive parameter radius. -/
  radius : Fraction.Rational
  /-- The parameter radius is strictly positive. -/
  radius_positive : 0 < radius
  /-- The radius fits the exact original continuation neighborhood. -/
  radius_original : radius ≤ neighborhood.radius
  /-- The radius fits continuation from the retained small inverse source. -/
  radius_continued : radius ≤ continued.radius
  /-- The radius pays the retained constant-fibre target box through the original observation's slope cache. -/
  radius_target : radius ≤ variationRadius (4 * inverse.fibre.radius ^ 2) site.denominatorSlope

constructive_injectivity Coordinates

namespace Coordinates

variable {neighborhood : Neighborhood polynomial degree site track}

/-- Compute original power-sheet inverse coordinates from only the retained source neighborhood.

The original derivative certificate, inverse source and continued region
are computed once and retained outside coordinate production. The cached
observation slope determines one positive parameter radius that pays their
actual target and continuation bounds.
-/
@[expose] def ofNeighborhood (neighborhood : Neighborhood polynomial degree site track) : Coordinates neighborhood :=
  let separation := neighborhood.sourceSeparation
  let inverse := RootIsolation.Track.Inverse.Neighborhood.ofTrack track
    (Power.Gaussian.Bezout.polynomial_nonzero (polynomial.eval site.center) degree)
    (by rw [Power.Gaussian.rootPolynomial_degree]; exact neighborhood.degreeAtLeastTwo) separation
  let continued := Neighborhood.ofTrack site (track.startingAt inverse.state) neighborhood.degreeAtLeastTwo
  let targetRadius := variationRadius (4 * inverse.fibre.radius ^ 2) site.denominatorSlope
  have targetPositive : 0 < targetRadius := variationRadius_positive
    (Fraction.Order.Arithmetic.mul_pos_direct (by decide)
      (Fraction.Order.Arithmetic.pow_pos_direct inverse.fibre.radius_positive 2)) site.denominatorSlope_positive.le
  let radius := min neighborhood.radius (min continued.radius targetRadius)
  { inverse := inverse
    continued := continued
    radius := radius
    radius_positive := Fraction.Order.Basic.lt_min neighborhood.radius_positive
      (Fraction.Order.Basic.lt_min continued.radius_positive targetPositive)
    radius_original := Fraction.Order.Basic.min_le_left _ _
    radius_continued := (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
    radius_target := (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _) }

/-- The actual parameter box is centered at the original polynomial observation. -/
@[expose] def box (coordinates : Coordinates neighborhood) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox site.center coordinates.radius coordinates.radius_positive.le

/-- The retained power-sheet parameter box is proper. -/
theorem box_proper (coordinates : Coordinates neighborhood) : coordinates.box.Proper :=
  centeredBox_proper site.center coordinates.radius_positive

/-- The original observation point lies inside the retained power-sheet parameter box. -/
theorem center_inside (coordinates : Coordinates neighborhood) : coordinates.box.Contains site.center :=
  centeredBox_center site.center coordinates.radius_positive.le

/-- The actual parameter box refines the same original continuation neighborhood. -/
theorem refines_original (coordinates : Coordinates neighborhood) : coordinates.box.Refines neighborhood.box :=
  centeredBox_refines site.center coordinates.radius_positive.le neighborhood.radius_positive.le
    coordinates.radius_original

/-- The actual parameter box refines continuation from the same retained small inverse source. -/
theorem refines_continued (coordinates : Coordinates neighborhood) :
    coordinates.box.Refines coordinates.continued.box :=
  centeredBox_refines site.center coordinates.radius_positive.le coordinates.continued.radius_positive.le
    coordinates.radius_continued

/-- The retained parameter box stays in the original polynomial observation ambient. -/
theorem box_refines (coordinates : Coordinates neighborhood) : coordinates.box.Refines site.ambient :=
  coordinates.refines_original.trans neighborhood.box_refines

/-- The original polynomial remains nonzero at every retained inverse-coordinate parameter. -/
theorem parameter_nonzero (coordinates : Coordinates neighborhood) {point : Gaussian.Basic.Canonical}
    (inside : coordinates.box.Contains point) : polynomial.eval point ≠ 0 :=
  neighborhood.parameter_nonzero (coordinates.refines_original.contains inside)

/-- The actual radicand displacement lies in the retained inverse source's constant-fibre target box. -/
theorem target_inside (coordinates : Coordinates neighborhood) {point : Gaussian.Basic.Canonical}
    (inside : coordinates.box.Contains point) :
    coordinates.inverse.fibre.box.Contains (polynomial.eval point - polynomial.eval site.center) := by
  have variation := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (coordinates.box_refines.contains inside) (coordinates.box_refines.contains coordinates.center_inside)
  rw [← site.denominatorSlope_eq] at variation
  have distance := coordinates.box.normSq_sub_le_diagonalSq inside coordinates.center_inside
  rw [box, Box.Square.Centered.BoxTransport.centeredBox_diagonalSq] at distance
  have movement := variation.trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance site.denominatorSlope_positive.le)
  have paid := variation_error_le_quarter site.denominatorSlope_positive.le coordinates.radius_positive.le
    coordinates.radius_target
  have targetBound : Gaussian.Norm.Basic.normSq (polynomial.eval point - polynomial.eval site.center) ≤
      coordinates.inverse.fibre.radius ^ 2 := (movement.trans paid).trans_eq (by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (4 * coordinates.inverse.fibre.radius ^ 2) * (4 : Fraction.Rational)⁻¹ =
          (4 * (4 : Fraction.Rational)⁻¹) * coordinates.inverse.fibre.radius ^ 2 := by ring1
      _ = coordinates.inverse.fibre.radius ^ 2 := by
        rw [Fraction.Field.mul_inv_cancel 4 (by decide), Fraction.Field.one_mul])
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le coordinates.inverse.fibre.radius_positive.le
  rw [Gaussian.Basic.sub_zero]
  exact targetBound

/-- The exact original constant-fibre coordinate at a retained polynomial parameter.

This view retains the complete original coordinate, including its sample
cache, defining target and prepared derivative. The original source and
target-inclusion evidence remain in its exact dependent type.
-/
@[expose] def Coordinate (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) : Type 1 :=
  Owner.Local.Fibre.Neighborhood.Coordinate coordinates.inverse.fibre
    (polynomial.eval point - polynomial.eval site.center) (coordinates.target_inside inside)

/-- Construct the original inverse power-sheet coordinate with one retained sample cache. -/
@[expose] def coordinate (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) : Coordinate coordinates point inside :=
  coordinates.inverse.fibre.coordinate (polynomial.eval point - polynomial.eval site.center)
    (coordinates.target_inside inside)

/-- View the same original constant-fibre track with the complete translated power-polynomial index. -/
@[expose] def powerTrack (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    Power.Track (polynomial.eval point) degree coordinates.inverse.state.box :=
  RootIsolation.Track.Transport.castWindingOneTrack
    (Power.Gaussian.fibre_polynomial_eq (polynomial.eval site.center) (polynomial.eval point) degree)
    rfl coordinate.source

/-- The translated power-track view retains the exact original coordinate source's initial box. -/
theorem powerTrack_initial_box (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    (coordinates.powerTrack point inside coordinate).initial.box = coordinate.source.initial.box :=
  RootIsolation.Track.Transport.castWindingOneTrack_initial_box _ _ coordinate.source

/-- The complete translated track has the same original retained coordinate name. -/
theorem powerTrack_named (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    CoherentRoot.named (coordinates.powerTrack point inside coordinate) = coordinate.value :=
  (RootIsolation.Track.Transport.castWindingOneTrack_named _ _ coordinate.source).trans
    ((congrArg CoherentRoot.named coordinate.source_eq).trans
      (RootIsolation.Track.Derivative.Coordinate.value_eq coordinate).symm)

/-- The translated power-track view begins on the same retained small inverse source box. -/
theorem powerTrack_initial_eq (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    (coordinates.powerTrack point inside coordinate).initial.box = coordinates.inverse.state.box :=
  (coordinates.powerTrack_initial_box point inside coordinate).trans
    ((congrArg (fun source => source.initial.box) coordinate.source_eq).trans
      (Owner.Local.Fibre.track_initial_box _ _ _ _ _ _ _))

/-- At the original observation, the retained inverse coordinate agrees with the same original source root name.

The translated track retains its original small source box, which refines
the source occurrence. Weak winding-track comparison and exact name
transport identify the original source root with the same stored coordinate.
-/
@[expose] def center_equivalent (coordinates : Coordinates neighborhood)
    (coordinate : Coordinate coordinates site.center coordinates.center_inside) :
    NamedEquivalent (Power.Track.root (neighborhood.parameter_nonzero neighborhood.center_inside) track).name
      coordinate.value.name := by
  let nonzero := neighborhood.parameter_nonzero neighborhood.center_inside
  let retained := coordinates.powerTrack site.center coordinates.center_inside coordinate
  have contains : retained.initial.box.Refines track.initial.box :=
    (coordinates.powerTrack_initial_eq site.center coordinates.center_inside coordinate).symm ▸
      coordinates.inverse.refinesInitial
  have same := Power.Track.rootEquivalent_of_initial_refines nonzero neighborhood.degreeAtLeastTwo
    track retained contains
  have rootName := Power.Track.root_equivalent_named nonzero retained
  rw [coordinates.powerTrack_named site.center coordinates.center_inside coordinate] at rootName
  exact same.trans rootName

/-- At the observation center, the same retained inverse agrees with the original continued neighborhood value. -/
@[expose] def original_center_equivalent (coordinates : Coordinates neighborhood)
    (coordinate : Coordinate coordinates site.center coordinates.center_inside) :
    NamedEquivalent (neighborhood.value site.center neighborhood.center_inside).name coordinate.value.name :=
  neighborhood.center_equivalent.symm.trans (coordinates.center_equivalent coordinate)

/-- Every retained inverse coordinate agrees with the same original continued neighborhood value.

The two target programs retain the same original source occurrence. One
transported winding owner and its supplied target elimination compare both
original named tracks. Exact track reindexing then identifies the retained
inverse coordinate, without choosing another root or changing either cache.
-/
@[expose] def original_equivalent (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    NamedEquivalent (neighborhood.value point (coordinates.refines_original.contains inside)).name
      coordinate.value.name := by
  let originalInside := coordinates.refines_original.contains inside
  let nonzero := neighborhood.parameter_nonzero originalInside
  let input := Power.Isolation.isolationInput nonzero degree neighborhood.degreeAtLeastTwo
  let elimination := input.elimination
  let provider := Clearance.Box.Line.Elimination.Provider.AxisClearances.canonical elimination
  let common := Continuation.transportedTrack input elimination track.initial
    (neighborhood.movement_small originalInside)
  let original := neighborhood.targetTrack point originalInside
  let retained := coordinates.powerTrack point inside coordinate
  have originalRefines : original.initial.box.Refines common.initial.box :=
    Box.Refinement.StrictInterior.refines (neighborhood.targetTrack_initial_strict point originalInside)
  have retainedRefines : retained.initial.box.Refines common.initial.box := by
    change (coordinates.powerTrack point inside coordinate).initial.box.Refines track.initial.box
    rw [coordinates.powerTrack_initial_eq point inside coordinate]
    exact coordinates.inverse.refinesInitial
  have originalToCommon :=
    (RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines input elimination provider common original
      originalRefines).symm
  have commonToRetained := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines input elimination
    provider common retained retainedRefines
  have actual := (Power.Track.root_equivalent_named nonzero original).trans
    (originalToCommon.trans commonToRetained)
  rw [coordinates.powerTrack_named point inside coordinate] at actual
  exact actual

/-- Every original cached inverse sample has its actual displayed power-radicand residual bound. -/
theorem input_power_residual (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) (index : Nat) :
    Gaussian.Norm.Basic.normSq (coordinate.input.sample index ^ degree.value - polynomial.eval point) ≤
      quarterRadius
        (CoherentRoot.residualScale
          (Dense.Gaussian.Fibre.polynomial
            (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
            (polynomial.eval point - polynomial.eval site.center)) coordinates.inverse.state.box
          coordinate.source) index := by
  have original := Owner.Local.Fibre.Neighborhood.Coordinate.input_residual
    (neighborhood := coordinates.inverse.fibre) (inside := coordinates.target_inside inside) coordinate index
  rw [Power.Gaussian.rootPolynomial_eval] at original
  have equal : coordinate.input.sample index ^ degree.value - polynomial.eval site.center -
      (polynomial.eval point - polynomial.eval site.center) =
      coordinate.input.sample index ^ degree.value - polynomial.eval point := by ring1
  rw [equal] at original
  exact original

/-- The original cached sample powers agree operationally with the actual polynomial radicand. -/
@[expose] def poweredInput_equivalent_parameter (coordinates : Coordinates neighborhood)
    (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    Equivalent (Sequence.Arithmetic.Power.approximation coordinate.input.toApproximation degree.value)
      (Sequence.Constant.constantApproximation (polynomial.eval point)) where
  compare := by
    intro leftStart rightStart target positive
    let scale := CoherentRoot.residualScale
      (Dense.Gaussian.Fibre.polynomial
        (Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
        (polynomial.eval point - polynomial.eval site.center)) coordinates.inverse.state.box coordinate.source
    have nonnegative : 0 ≤ scale := CoherentRoot.residualScale_nonneg _ _ coordinate.source
    let index := Approximation.Rational.Geometric.Search.firstQuarterBelow scale leftStart target
    have accurate := Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate
      scale nonnegative leftStart target positive
    exact
      { leftIndex := index
        rightIndex := rightStart
        left_ge := Approximation.Rational.Geometric.Search.firstQuarterBelow_ge scale leftStart target
        right_ge := Nat.le_refl rightStart
        close := by
          intro leftLater _rightLater leftOrder _rightOrder
          change Gaussian.Norm.Basic.normSq
            (coordinate.input.sample leftLater ^ degree.value - polynomial.eval point) < target
          exact (coordinates.input_power_residual point inside coordinate leftLater).trans_lt
            ((quarterRadius_antitone nonnegative leftOrder).trans_lt accurate) }

/-- The same retained inverse power-sheet value satisfies the original polynomial-coordinate power equation.

The actual stored geometric samples supply the residual payment. Named
positive-power arithmetic is compared with those same samples, preserving
the original inverse value and source occurrence throughout the request.
-/
@[expose] def power_equation (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : Coordinate coordinates point inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower coordinate.value (degree.value - 1)).name
      (Name.Basic.Named.exact (polynomial.eval point)) := by
  let sampled := CoherentNamed.ofApproximation coordinate.input.toApproximation
  have replace := Name.Coherent.Power.positivePower_respects coordinate.value sampled
    coordinate.value_equivalent_input (degree.value - 1)
  have powered := Sequence.Arithmetic.Power.positivePower_toApproximation
    coordinate.input.toApproximation (degree.value - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)] at powered
  exact replace.trans (powered.trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (coordinates.poweredInput_equivalent_parameter point inside coordinate)).trans
      (Sequence.Name.Exact.exact_toConstantNamed (polynomial.eval point)).symm))

end Coordinates

end Purelib.RootIsolation.Power.Track.Neighborhood
