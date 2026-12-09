module

public import Purelib.Curves.Superelliptic.Differentials.Charts
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Approximation.Gaussian.Name.Coherent.Apart.Scale

/-!
# Monomial coefficients on the retained infinity-component banks

One original Progressive value preparation pays the unit denominator even
at parameter zero. An exact product retains its actual prepared unit and
monomial coefficient. Punctured comparison consumes the same saved affine
Trace pair and unit Jet, without substituting a default infinity bank.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

namespace Differential

variable {sheets : Nat} {curve : Curve sheets}
  {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Power.Track.Neighborhood polynomial degree site track}
  {coordinates : Power.Track.Neighborhood.Coordinates neighborhood}

/-- The original residual floor, actual division-safe unit pair and same regular monomial coefficient.

The original bank, constant input and complete Progressive output remain
indices. Both the unit and its apartness are retained as the exact pair
produced by that floor on that output, before the coefficient is computed.
-/
@[expose] def InfinityPreparation (differential : Differential curve) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point)
    (output : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => inside)) : Type 1 :=
  (floor : Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation coordinates) ×
    (unit : {value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name //
      value = ⟨floor.value output, floor.apart output⟩}) ×
      {coefficient : CoherentNamed // coefficient =
        differential.infinityCoefficientAt point unit.val.1 unit.val.2}

/-- Prepare one regular coefficient from the actual saved output and original region-wide residual floor.

The unit and its apartness are bound before the coefficient builder. This
operation constructs no inverse-coordinate family or default infinity bank;
its parameter is allowed to be zero.
-/
def prepareInfinity (differential : Differential curve) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point)
    (output : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => inside)) :
    InfinityPreparation differential point inside output :=
  let floor := Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation.ofCoordinates coordinates
  let unit := floor.value output
  let apart := floor.apart output
  let coefficient := differential.infinityCoefficientAt point unit apart
  ⟨floor, ⟨⟨unit, apart⟩, rfl⟩, ⟨coefficient, rfl⟩⟩

namespace InfinityPreparation

variable {differential : Differential curve} {point : Gaussian.Basic.Canonical}
  {inside : coordinates.box.Contains point}
  {output : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => inside)}

/-- Read the retained original region-wide unit residual floor. -/
@[expose] def floor (stage : InfinityPreparation differential point inside output) :
    Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation coordinates := stage.1

/-- Read the actual division-safe unit name retained before the coefficient builder. -/
@[expose] def unit (stage : InfinityPreparation differential point inside output) : CoherentNamed := stage.2.1.val.1

/-- Read whole-ball apartness of that same retained unit name. -/
@[expose] def apart (stage : InfinityPreparation differential point inside output) :
    Name.Basic.Named.Apart stage.unit.name := stage.2.1.val.2

/-- Read the actual original repeated-division coefficient retained by the preparation. -/
@[expose] def coefficient (stage : InfinityPreparation differential point inside output) : CoherentNamed :=
  stage.2.2.val

/-- The retained coefficient has the exact original indexed numerator and actual unit denominator. -/
theorem coefficient_eq (stage : InfinityPreparation differential point inside output) :
    stage.coefficient = differential.infinityCoefficientAt point stage.unit stage.apart := stage.2.2.property

/-- The retained unit is the same original floor's prepared value of the saved Progressive output. -/
theorem unit_eq (stage : InfinityPreparation differential point inside output) :
    stage.unit = stage.floor.value output :=
  congrArg (fun value : (name : CoherentNamed) × Name.Basic.Named.Apart name.name => value.1)
    stage.2.1.property

/-- The actual saved Progressive output agrees with the unit retained by the coefficient preparation. -/
def output_equivalent (stage : InfinityPreparation differential point inside output) :
    NamedEquivalent output.value.name stage.unit.name :=
  (stage.floor.equivalent output).transport rfl
    (congrArg (fun value : CoherentNamed => value.name) stage.unit_eq.symm)

/-- A second actual exact-coordinate cache at the same bank agrees with this saved division-safe unit. -/
def coordinate_equivalent (stage : InfinityPreparation differential point inside output)
    (coordinate : coordinates.Coordinate point inside) :
    NamedEquivalent coordinate.value.name stage.unit.name :=
  (Power.Track.Neighborhood.Coordinates.Progressive.exact_equivalent point inside output coordinate).symm.trans
    stage.output_equivalent

/-- The retained coefficient agrees with the original actual-unit expression without rebuilding the coefficient. -/
def equivalent (stage : InfinityPreparation differential point inside output) :
    NamedEquivalent stage.coefficient.name
      (differential.infinityCoefficientAt point stage.unit stage.apart).name :=
  (NamedEquivalent.refl _).transport rfl (congrArg (fun value : CoherentNamed => value.name) stage.coefficient_eq)

/-- The original unit power clears the actual saved regular coefficient, including at parameter zero. -/
def mul_unit (stage : InfinityPreparation differential point inside output) :
    NamedEquivalent
      (CoherentNamed.mul stage.coefficient
        (Name.Coherent.Power.namedPower stage.unit differential.denominatorPower)).name
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        point ^ differential.infinityOrder)).name :=
  (Congruence.coherentMul_respects stage.coefficient
    (differential.infinityCoefficientAt point stage.unit stage.apart)
    (Name.Coherent.Power.namedPower stage.unit differential.denominatorPower)
    (Name.Coherent.Power.namedPower stage.unit differential.denominatorPower)
    stage.equivalent (NamedEquivalent.refl _)).trans
      (differential.infinityCoefficientAt_mul_unit point stage.unit stage.apart)

/-- At zero the same saved coefficient has the legal monomial's constant numerator or zero. -/
theorem origin {inside : coordinates.box.Contains 0}
    {output : coordinates.Progressive (GeometricApproximation.exact 0) (fun _ => inside)}
    (stage : InfinityPreparation differential 0 inside output) :
    stage.coefficient = CoherentNamed.divPower
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (if differential.infinityOrder = 0 then 1 else 0))) stage.unit stage.apart differential.denominatorPower :=
  stage.coefficient_eq.trans (differential.infinityCoefficientAt_origin stage.unit stage.apart)

end InfinityPreparation
end Differential

namespace Charts.Infinity.RootProducts.ComponentCoordinates

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}

/-- Prepare a regular indexed coefficient directly from the same saved component Progressive output. -/
def prepareDifferential (charts : ComponentCoordinates prepared) (differential : Differential curve)
    (component : Fin prepared.components.components.length) (point : Gaussian.Basic.Canonical)
    (inside : (charts.coordinates component).box.Contains point)
    (output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)) :
    differential.InfinityPreparation point inside output :=
  differential.prepareInfinity point inside output

/-- The retained component observation has the original infinity parameter zero as its center. -/
private theorem site_center (charts : ComponentCoordinates prepared) : charts.site.val.center = 0 :=
  congrArg ObservationNeighborhood.center charts.site.property

/-- Prepare the origin coefficient from the same already saved component-center output.

The original observation's positive unit floor pays every division. No
parameter apartness, new coordinate, inverse family or alternate curve
for the possibly constant balanced polynomial is constructed.
-/
def prepareOriginDifferential (charts : ComponentCoordinates prepared) (differential : Differential curve)
    (component : Fin prepared.components.components.length) :
    differential.InfinityPreparation charts.site.val.center (charts.coordinates component).center_inside
      (charts.origin component) :=
  charts.prepareDifferential differential component charts.site.val.center
    (charts.coordinates component).center_inside (charts.origin component)

/-- The same actual center-output preparation has the zero-parameter regular coefficient readback. -/
theorem origin_coefficient (charts : ComponentCoordinates prepared) (differential : Differential curve)
    (component : Fin prepared.components.components.length)
    (stage : differential.InfinityPreparation charts.site.val.center (charts.coordinates component).center_inside
      (charts.origin component)) :
    stage.coefficient = CoherentNamed.divPower
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (if differential.infinityOrder = 0 then 1 else 0))) stage.unit stage.apart differential.denominatorPower :=
  stage.coefficient_eq.trans
    ((congrArg (fun point : Gaussian.Basic.Canonical =>
      differential.infinityCoefficientAt point stage.unit stage.apart) charts.site_center).trans
        (differential.infinityCoefficientAt_origin stage.unit stage.apart))

/-- The origin coefficient's actual retained unit agrees with the same saved leading-root product reading. -/
def origin_unit_equivalent (charts : ComponentCoordinates prepared) (differential : Differential curve)
    (component : Fin prepared.components.components.length)
    (stage : differential.InfinityPreparation charts.site.val.center (charts.coordinates component).center_inside
      (charts.origin component)) :
    NamedEquivalent stage.unit.name (prepared.reading (baseLabel prepared component)).name :=
  stage.output_equivalent.symm.trans (charts.origin_equivalent component)

/-- The actual saved coefficient equals its affine monomial against the same saved base tangent channel.

The regular coefficient uses the same output's division-safe unit. Its affine
y presentation is the original prepared exact scaling of that unit; the
separate paired-image law below connects it to the second saved trace channel.
-/
def differential_affine_trace (charts : ComponentCoordinates prepared) (differential : Differential curve)
    {component : Fin prepared.components.components.length} {firstPoint secondPoint : Gaussian.Basic.Canonical}
    {firstInside : (charts.coordinates component).box.Contains firstPoint}
    {secondInside : (charts.coordinates component).box.Contains secondPoint}
    {first : (charts.coordinates component).Coordinate firstPoint firstInside}
    {second : (charts.coordinates component).Coordinate secondPoint secondInside}
    {firstNonzero : firstPoint ≠ 0} {secondNonzero : secondPoint ≠ 0}
    (trace : AffineTrace charts component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero)
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact secondPoint)
      (fun _ => secondInside)}
    (stage : differential.InfinityPreparation secondPoint secondInside output) :
    NamedEquivalent stage.coefficient.name
      (CoherentNamed.mul
        (differential.coefficient (base curve secondPoint)
          (stage.unit.scalePrepared stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
            (rootScalar_nonzero curve secondPoint secondNonzero))
          (stage.unit.scalePreparedApart stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
            (rootScalar_nonzero curve secondPoint secondNonzero)))
        (CoherentNamed.ofApproximation trace.traces.1.slopeApproximation)).name :=
  let affine := differential.coefficient (base curve secondPoint)
    (stage.unit.scalePrepared stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
      (rootScalar_nonzero curve secondPoint secondNonzero))
    (stage.unit.scalePreparedApart stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
      (rootScalar_nonzero curve secondPoint secondNonzero))
  stage.equivalent.trans
    ((differential.infinityCoefficientAt_affine secondPoint stage.unit stage.apart secondNonzero).trans
      (Congruence.coherentMul_respects affine affine
        (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
          (secondPoint ^ (curve.infinityBasePower + 1))⁻¹))
        (CoherentNamed.ofApproximation trace.traces.1.slopeApproximation)
        (NamedEquivalent.refl _) trace.base_slope_equivalent.symm))

/-- The actual saved trace bases agree with the same base and prepared affine-unit presentation of the coefficient.

Both channels start from the retained paired trace's existing base readback.
The second channel then uses original exact-input Progressive agreement and
whole-ball scaling preparation on the same actual saved unit.
-/
def differential_affine_bases (charts : ComponentCoordinates prepared) (differential : Differential curve)
    {component : Fin prepared.components.components.length} {firstPoint secondPoint : Gaussian.Basic.Canonical}
    {firstInside : (charts.coordinates component).box.Contains firstPoint}
    {secondInside : (charts.coordinates component).box.Contains secondPoint}
    {first : (charts.coordinates component).Coordinate firstPoint firstInside}
    {second : (charts.coordinates component).Coordinate secondPoint secondInside}
    {firstNonzero : firstPoint ≠ 0} {secondNonzero : secondPoint ≠ 0}
    (trace : AffineTrace charts component firstPoint secondPoint firstInside secondInside first second
      firstNonzero secondNonzero)
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact secondPoint)
      (fun _ => secondInside)}
    (stage : differential.InfinityPreparation secondPoint secondInside output) :
    NamedEquivalent trace.traces.1.baseApproximation.toNamed (base curve secondPoint).name ×
      NamedEquivalent trace.traces.2.baseApproximation.toNamed
        (stage.unit.scalePrepared stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
          (rootScalar_nonzero curve secondPoint secondNonzero)).name := by
  let scalar := CoherentNamed.Coherence.exact (secondPoint ^ curve.infinityRootPower)⁻¹
  have units := Congruence.coherentMul_respects scalar scalar second.value stage.unit
    (NamedEquivalent.refl _) (stage.coordinate_equivalent second)
  have scaled := stage.unit.scalePreparedEquivalent stage.apart (secondPoint ^ curve.infinityRootPower)⁻¹
    (rootScalar_nonzero curve secondPoint secondNonzero)
  let readback := trace.base_equivalent
  exact ⟨readback.1, readback.2.trans (units.trans scaled)⟩

end Charts.Infinity.RootProducts.ComponentCoordinates

end Purelib.Curves.Superelliptic
