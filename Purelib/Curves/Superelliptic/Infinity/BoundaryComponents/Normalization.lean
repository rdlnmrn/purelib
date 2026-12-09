module

public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field

/-!
# Normalized signed boundary readings

Original power programs, scalar normalization and named comparison are retained together.
A common builder consumes the already selected unit and signed sample program.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (PowerRealization)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)

set_option genInjectivity false in
/-- Original finite power realizations, their actual scalar product program and its operational unit comparison.

The two power caches are the existing PowerRealization objects. The exact
record retains their actual named and geometric prefixes, one normalized
product and an Equivalent on the original geometric reading programs.
-/
structure NormalizedReadings (source unit : GeometricApproximation) (point : Canonical)
    (baseCount rootCount : Nat) : Type 1 where
  /-- The same original numerator power realization. -/
  numerator : PowerRealization (CoherentNamed.ofApproximation source.toApproximation) source baseCount
  /-- The same original unit-power realization. -/
  unitPower : PowerRealization (CoherentNamed.ofApproximation unit.toApproximation) unit baseCount
  /-- The normalized geometric product and its pointwise sample formula. -/
  normalized : {value : GeometricApproximation // ∀ index,
    value.sample index = source.sample index ^ baseCount * (point ^ rootCount)⁻¹}
  /-- The operational comparison between the normalized program and the retained unit power. -/
  comparison : Equivalent normalized.val.toApproximation unitPower.source.toApproximation

namespace NormalizedReadings

variable {source unit : GeometricApproximation} {point : Canonical} {baseCount rootCount : Nat}

/-- Read the original geometric product formed from the retained numerator and exact scalar. -/
def program (readings : NormalizedReadings source unit point baseCount rootCount) : GeometricApproximation :=
  readings.normalized.val

/-- The normalized program reads the actual original signed sample at its same index. -/
theorem program_sample (readings : NormalizedReadings source unit point baseCount rootCount) (index : Nat) :
    readings.program.sample index = source.sample index ^ baseCount * (point ^ rootCount)⁻¹ :=
  readings.normalized.property index

/-- The saved unit power reads the same original unit at its independently chosen index. -/
theorem unit_sample (readings : NormalizedReadings source unit point baseCount rootCount) (index : Nat) :
    readings.unitPower.source.sample index = unit.sample index ^ baseCount :=
  (congrArg (fun program : GeometricApproximation => program.sample index) readings.unitPower.source_eq).trans
    (unit.pow_sample baseCount index)

/-- Read the actual comparison between the supplied normalized program and saved unit power. -/
def equivalent (readings : NormalizedReadings source unit point baseCount rootCount) :
    Equivalent readings.program.toApproximation readings.unitPower.source.toApproximation := readings.comparison

end NormalizedReadings

/-- Materialize the original powers and scalar product before transporting their named normalization.

The existing finite power realizations keep both channels and source
programs. The exact-denominator quotient bridge consumes their actual
cached channels; no canonical sampling clock is identified with a raw
geometric index and no inverse coordinate is constructed here.
-/
def prepareNormalizedReadings (source unit : GeometricApproximation) (point : Canonical)
    (nonzero : point ≠ 0) (apart : Name.Basic.Named.Apart (CoherentNamed.Coherence.exact point).name)
    (baseCount rootCount : Nat)
    (named : NamedEquivalent
      (CoherentNamed.divPower
        (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) baseCount)
        (CoherentNamed.Coherence.exact point) apart rootCount).name
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation unit.toApproximation) baseCount).name) :
    NormalizedReadings source unit point baseCount rootCount := by
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let unitName := CoherentNamed.ofApproximation unit.toApproximation
  let numerator := PowerRealization.build sourceName source (NamedEquivalent.refl _) baseCount
  let unitPower := PowerRealization.build unitName unit (NamedEquivalent.refl _) baseCount
  let scalar := (point ^ rootCount)⁻¹
  let scalarProgram := GeometricApproximation.exact scalar
  let program := numerator.source.mul scalarProgram
  have numeratorSample (index : Nat) : numerator.source.sample index = source.sample index ^ baseCount :=
    (congrArg (fun actual : GeometricApproximation => actual.sample index) numerator.source_eq).trans
      (source.pow_sample baseCount index)
  have programSample (index : Nat) :
      program.sample index = source.sample index ^ baseCount * (point ^ rootCount)⁻¹ :=
    (GeometricApproximation.mul_sample numerator.source scalarProgram index).trans
      (congrArg₂ (fun first last : Canonical => first * last)
        (numeratorSample index) (GeometricApproximation.exact_sample scalar index))
  have cachedNamed := named.transport
    (congrArg (fun actual : CoherentNamed =>
      (CoherentNamed.divPower actual (CoherentNamed.Coherence.exact point) apart rootCount).name)
      numerator.channel_eq.symm)
    (congrArg (fun actual : CoherentNamed => actual.name) unitPower.channel_eq.symm)
  have scalarRead := Geometric.Coherent.Comparison.exact_agreesWith scalar scalarProgram (fun _ => rfl)
  have productRead := Geometric.Coherent.Comparison.mul_agreesWith
    (CoherentNamed.Coherence.exact scalar) numerator.channel scalarProgram numerator.source program
    scalarRead numerator.equivalent (by
      intro index
      change numerator.source.sample index * scalar = scalar * numerator.source.sample index
      exact _root_.mul_comm _ _)
  have quotientRead :=
    (CoherentNamed.divPower.by_exact numerator.channel point nonzero apart rootCount).trans productRead
  let equivalent := program.equivalent_of_named unitPower.source
    (quotientRead.symm.trans (cachedNamed.trans unitPower.equivalent))
  exact ⟨numerator, unitPower, ⟨program, programSample⟩, equivalent⟩

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
