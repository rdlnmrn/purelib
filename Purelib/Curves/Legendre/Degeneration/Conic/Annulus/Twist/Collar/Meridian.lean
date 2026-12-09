module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Preparation
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Transport
public import Purelib.Curves.Legendre.Degeneration.Conic
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Annulus
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian.Boundary
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic

/-! # Named collar transport on the Legendre meridian

The paired radial phase is sampled once from the given original profile. Its
two squares compensate one another, and the independent squared loop phase
changes the conic product to the actual smoothing parameter of the target
fibre. The two conic transports use opposite assignments of those factors.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic (exact_mul)
open Purelib.Curves.Legendre.Degeneration.CoordinateChannels (Profile)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)

variable {site : Fin 2} {parameter base : Canonical} {source : CoherentNamed}
  {unit : Owner ((unitPolynomial site).eval base)}
  {channels : CoordinateChannels site parameter base source unit}
  {bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational)}

/-- Compare an actual product against the product of the displayed exact factors. -/
private def product_exact {first last : CoherentNamed} {a b : Canonical}
    (first_eq : NamedEquivalent first.name (Named.exact a))
    (last_eq : NamedEquivalent last.name (Named.exact b)) :
    NamedEquivalent (first.mul last).name (Named.exact (a * b)) :=
  (Congruence.coherentMul_respects first (Coherence.exact a) last (Coherence.exact b)
    first_eq last_eq).trans (exact_mul a b)

/-- The two radial square factors still have unit product. -/
private def square_unit (forward backward : CoherentNamed)
    (unit : NamedEquivalent (forward.mul backward).name (Named.exact 1)) :
    NamedEquivalent ((forward.mul forward).mul (backward.mul backward)).name (Named.exact 1) := by
  let paired := forward.mul backward
  have multiplied := product_exact (first := paired) (last := paired) unit unit
  have collapsed := NamedEquivalent.transport rfl
    (congrArg Named.exact (Basic.mul_one (1 : Canonical))) multiplied
  exact (Laws.coherentMul_squares_interchange forward backward).trans collapsed

/-- A loop factor times the cancelling radial squares compares with that same exact loop value. -/
private def phase_product (forward backward loop : CoherentNamed) (loopPower : Canonical)
    (unit : NamedEquivalent (forward.mul backward).name (Named.exact 1))
    (loopCompared : NamedEquivalent loop.name (Named.exact loopPower)) :
    NamedEquivalent ((forward.mul forward).mul (loop.mul (backward.mul backward))).name
      (Named.exact loopPower) := by
  let first := forward.mul forward
  let last := backward.mul backward
  have multiplied := product_exact (first := loop) (last := first.mul last)
    loopCompared (square_unit forward backward unit)
  have collapsed := NamedEquivalent.transport rfl
    (congrArg Named.exact (Basic.mul_one loopPower)) multiplied
  exact (Laws.coherentMul_left_comm first loop last).trans collapsed

set_option genInjectivity false in
/-- Factory-origin laws for the shared phase factors of both meridian transports. -/
structure CollarPhasesLaws {height : GeometricApproximation}
    (clipped : { value : GeometricApproximation // value = height.clipReal }) (time : Rational)
    (radial : Collar.PhaseNames (height := height) clipped time)
    (forward backward loop moving : CoherentNamed) : Prop where
  /-- The paired phase was constructed by the original collar phase factory. -/
  radial_eq : radial = Collar.phaseNames (height := height) clipped time
  /-- The forward square uses the actual cached forward phase twice. -/
  forward_eq : forward = radial.2.val.forward.mul radial.2.val.forward
  /-- The backward square uses the actual cached backward phase twice. -/
  backward_eq : backward = radial.2.val.backward.mul radial.2.val.backward
  /-- The exact cache uses the phase of the given meridian time. -/
  loop_eq : loop = Coherence.exact ((Twist.phase time).value ^ 2)
  /-- The moving factor uses the actual loop and backward radial square. -/
  moving_eq : moving = loop.mul backward

set_option genInjectivity false in
/-- The shared phase factors of both meridian transports on a retained collar profile.

The squared radial phases retain their original factories. The factor
carrying the moving smoothing parameter includes the squared loop phase.
The two transport factors have that squared loop phase as their product.
-/
structure CollarPhases {height : GeometricApproximation}
    (clipped : { value : GeometricApproximation // value = height.clipReal }) (time : Rational) where
  /-- The actual paired radial phase at this time on the original profile. -/
  radial : Collar.PhaseNames (height := height) clipped time
  /-- The squared forward radial phase. -/
  forward : CoherentNamed
  /-- The squared conjugate radial phase. -/
  backward : CoherentNamed
  /-- The original exact squared meridian phase. -/
  loop : CoherentNamed
  /-- The transport factor carrying the moving smoothing parameter. -/
  moving : CoherentNamed
  /-- The actual two factors change the conic product by the squared loop phase. -/
  product : NamedEquivalent (forward.mul moving).name (Named.exact ((Twist.phase time).value ^ 2))
  /-- Factory-origin laws for the retained radial, loop and moving factors. -/
  laws : CollarPhasesLaws clipped time radial forward backward loop moving

namespace CollarPhases

/-- The paired phase was constructed by the original collar phase factory. -/
theorem radial_eq {height : GeometricApproximation}
    {clipped : { value : GeometricApproximation // value = height.clipReal }} {time : Rational}
    (phases : CollarPhases (height := height) clipped time) :
    phases.radial = Collar.phaseNames (height := height) clipped time :=
  phases.laws.radial_eq

/-- The forward square uses the actual cached forward phase twice. -/
theorem forward_eq {height : GeometricApproximation}
    {clipped : { value : GeometricApproximation // value = height.clipReal }} {time : Rational}
    (phases : CollarPhases (height := height) clipped time) :
    phases.forward = phases.radial.2.val.forward.mul phases.radial.2.val.forward :=
  phases.laws.forward_eq

/-- The backward square uses the actual cached backward phase twice. -/
theorem backward_eq {height : GeometricApproximation}
    {clipped : { value : GeometricApproximation // value = height.clipReal }} {time : Rational}
    (phases : CollarPhases (height := height) clipped time) :
    phases.backward = phases.radial.2.val.backward.mul phases.radial.2.val.backward :=
  phases.laws.backward_eq

/-- The exact cache uses the phase of the given meridian time. -/
theorem loop_eq {height : GeometricApproximation}
    {clipped : { value : GeometricApproximation // value = height.clipReal }} {time : Rational}
    (phases : CollarPhases (height := height) clipped time) :
    phases.loop = Coherence.exact ((Twist.phase time).value ^ 2) :=
  phases.laws.loop_eq

/-- The moving factor uses the actual loop and backward radial square. -/
theorem moving_eq {height : GeometricApproximation}
    {clipped : { value : GeometricApproximation // value = height.clipReal }} {time : Rational}
    (phases : CollarPhases (height := height) clipped time) :
    phases.moving = phases.loop.mul phases.backward :=
  phases.laws.moving_eq

end CollarPhases

/-- Prepare the common meridian factors once from the actual collar profile.

The two squared radial factors cancel by the original paired phase's unit
comparison. Associativity and commutativity isolate the single loop factor.
-/
def collarPhases (profile : Profile channels bound) (time : Rational) :
    CollarPhases (height := profile.1.val) profile.2 time := by
  let radial := Collar.phaseNames (height := profile.1.val) profile.2 time
  let forwardPhase := radial.2.val.forward
  let backwardPhase := radial.2.val.backward
  let forward := forwardPhase.mul forwardPhase
  let backward := backwardPhase.mul backwardPhase
  let loopPower := (Twist.phase time).value ^ 2
  let loop := Coherence.exact loopPower
  let moving := loop.mul backward
  have product := phase_product forwardPhase backwardPhase loop loopPower radial.2.val.unit
    (NamedEquivalent.refl loop.name)
  exact ⟨radial, forward, backward, loop, moving, product, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

set_option genInjectivity false in
/-- An actual named conic image of the supplied channels over the displayed meridian time.

The coordinate products retain their original factors. Their product
compares with the smoothing coefficient of the actual target fibre.
-/
structure NamedImage (channels : CoordinateChannels site parameter base source unit)
    (time : Rational) (plusFactor minusFactor : CoherentNamed) where
  /-- The transported plus coordinate. -/
  plus : CoherentNamed
  /-- The plus coordinate uses the supplied factor and original plus channel. -/
  plus_eq : plus = plusFactor.mul channels.plus
  /-- The transported minus coordinate. -/
  minus : CoherentNamed
  /-- The minus coordinate uses the supplied factor and original minus channel. -/
  minus_eq : minus = minusFactor.mul channels.minus
  /-- The transported coordinates satisfy the conic equation over the target parameter. -/
  product : NamedEquivalent (plus.mul minus).name (Named.exact (smoothing site (parameterAt site parameter time)))

/-- Apply the given meridian factors to the original channels and derive their target-fibre product. -/
private def namedImage (channels : CoordinateChannels site parameter base source unit) (time : Rational)
    (plusFactor minusFactor : CoherentNamed)
    (factors : NamedEquivalent (plusFactor.mul minusFactor).name (Named.exact ((Twist.phase time).value ^ 2))) :
    NamedImage channels time plusFactor minusFactor :=
  let plus := plusFactor.mul channels.plus
  let minus := minusFactor.mul channels.minus
  let compared := (Laws.coherentMul_interchange plusFactor channels.plus minusFactor channels.minus).trans
    (NamedEquivalent.transport rfl (congrArg Named.exact (smoothing_at site parameter time).symm)
      (product_exact factors channels.product))
  ⟨plus, rfl, minus, rfl, compared⟩

variable {time : Rational}

/-- Transport the given named collar channels over the actual meridian. -/
def transportNamed (profile : Profile channels bound)
    (phases : CollarPhases (height := profile.1.val) profile.2 time) :
    NamedImage channels time phases.forward phases.moving :=
  namedImage channels time phases.forward phases.moving phases.product

/-- Transport the same collar channels using the factor assignment fixing the large boundary coordinates. -/
def largeTransportNamed (profile : Profile channels bound)
    (phases : CollarPhases (height := profile.1.val) profile.2 time) :
    NamedImage channels time phases.moving phases.forward :=
  namedImage channels time phases.moving phases.forward
    ((Laws.coherentMul_comm phases.moving phases.forward).trans phases.product)

section ExactComparison

variable {point : Point site parameter} {cofactor : Lift.CofactorOwner point}
  (original : Lift point cofactor) (profile : Profile original.coordinates bound)
  (phases : CollarPhases (height := profile.1.val) profile.2 time) (inside : Contains site parameter point.plus)
  (timeInside : 0 ≤ time ∧ time ≤ 1)

/-- The actual forward radial square compares with the exact radial-time phase squared. -/
private def forward_exact :
    NamedEquivalent phases.forward.name
      (Named.exact ((Twist.phase (time * Twist.radialParameter site parameter point.plus)).value ^ 2)) := by
  let height := Twist.radialParameter site parameter point.plus
  have exactPhase := Collar.PhaseNames.forward_boundary phases.radial timeInside height
    (Twist.radialParameter_inside bound inside) (original.profile_height (profile := profile))
  exact NamedEquivalent.transport (congrArg CoherentNamed.name phases.forward_eq.symm)
    (congrArg Named.exact (pow_two _).symm) (product_exact exactPhase exactPhase)

/-- The actual moving factor compares with the original loop phase times the conjugate radial square. -/
private def moving_exact :
    NamedEquivalent phases.moving.name
      (Named.exact ((Twist.phase time).value ^ 2 *
        (Twist.phase (time * Twist.radialParameter site parameter point.plus)).value.conj ^ 2)) := by
  let height := Twist.radialParameter site parameter point.plus
  have exactPhase := Collar.PhaseNames.backward_boundary phases.radial timeInside height
    (Twist.radialParameter_inside bound inside) (original.profile_height (profile := profile))
  have backward := NamedEquivalent.transport (congrArg CoherentNamed.name phases.backward_eq.symm)
    (congrArg Named.exact (pow_two _).symm) (product_exact exactPhase exactPhase)
  have loop := NamedEquivalent.transport (congrArg CoherentNamed.name phases.loop_eq.symm)
    rfl (NamedEquivalent.refl (Named.exact ((Twist.phase time).value ^ 2)))
  exact NamedEquivalent.transport (congrArg CoherentNamed.name phases.moving_eq.symm)
    rfl (product_exact loop backward)

/-- Compare the two actual named coordinates with the independent exact conic transport.

The same phases and retained output enter both comparisons. The input Lift
supplies the original plus and minus comparisons and the radial profile
comparison. The conclusion holds at every admitted time.
-/
def transportNamed_agrees (image : NamedImage original.coordinates time phases.forward phases.moving) :
    NamedEquivalent image.plus.name (Named.exact (transport time point).plus) ×
      NamedEquivalent image.minus.name (Named.exact (transport time point).minus) :=
  ⟨NamedEquivalent.transport (congrArg CoherentNamed.name image.plus_eq.symm)
      (congrArg Named.exact (transport_plus time point).symm)
      (product_exact (forward_exact original profile phases inside timeInside) original.plus_agrees),
    NamedEquivalent.transport (congrArg CoherentNamed.name image.minus_eq.symm)
      (congrArg Named.exact (transport_minus time point).symm)
      (product_exact (moving_exact original profile phases inside timeInside) original.minus_agrees)⟩

/-- Compare the retained named large-boundary image with the exact large-boundary transport.

The same original profile and phase comparisons apply with the opposite
factor assignment. Both comparisons refer to the actual target fibre.
-/
def largeTransportNamed_agrees (image : NamedImage original.coordinates time phases.moving phases.forward) :
    NamedEquivalent image.plus.name (Named.exact (largeTransport time point).plus) ×
      NamedEquivalent image.minus.name (Named.exact (largeTransport time point).minus) :=
  ⟨NamedEquivalent.transport (congrArg CoherentNamed.name image.plus_eq.symm)
      (congrArg Named.exact (largeTransport_plus time point).symm)
      (product_exact (moving_exact original profile phases inside timeInside) original.plus_agrees),
    NamedEquivalent.transport (congrArg CoherentNamed.name image.minus_eq.symm)
      (congrArg Named.exact (largeTransport_minus time point).symm)
      (product_exact (forward_exact original profile phases inside timeInside) original.minus_agrees)⟩

end ExactComparison

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

end
