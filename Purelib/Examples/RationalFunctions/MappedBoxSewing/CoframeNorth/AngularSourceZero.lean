module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawAggregate
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceLeft
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBoundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourcePhysical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBottom

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source.Zero

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Jacobian.Boundary

/-- Retain exactly the original bottom and stationary-left programmes as the two actual constant-source operands. -/
@[expose] public def programs : VectorData RefinementProgram 2 :=
  .cons (Boundary.programs.get 0) (.cons (Boundary.programs.get 3) .nil)

/-- Retain both complete original observations, including the same completed head-to-geometric controllers. -/
@[expose] public def observations : DependentVector fun side : Fin 2 => (programs.get side).Observation :=
  .cons (Boundary.observations.get 0) (.cons (Boundary.observations.get 3) .nil)

/-- Both actual zero-source operands keep their full original programme-bank equation. -/
private theorem programs_original : programs =
    .cons (Boundary.programs.get 0) (.cons (Boundary.programs.get 3) .nil) := by rfl

/-- The complete original bottom/left cache values remain the same retained observations. -/
private theorem observations_original : observations =
    .cons (Boundary.observations.get 0) (.cons (Boundary.observations.get 3) .nil) := by rfl

/-- Actual bottom polynomial ray geometry and the original stationary-left jets prove both source admissions to zero. -/
public theorem admitted (side : Fin 2) : (programs.get side).Admits (fun _ => (0 : Canonical)) := by
  rcases (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side with rfl | rfl
  · exact Bottom.admitted
  · exact Left.stationary_admitted

/-- The exact paid-factor type retains the same original source observation and its own productive head. -/
@[expose] public def Meaning (side : Fin 2) : Type :=
  NamedEquivalent (observations.get side).output.name (CoherentNamed.Coherence.exact 0).name

/-- Adopt the complete old stationary side2 payment already retained by its original raw-source aggregate. -/
public abbrev stationaryMeaning := SurfaceReference.Triangle.Raw.Aggregate.sideZero

/-- Construct only the absent bottom payment, retaining the actual original stationary-left payment unchanged. -/
@[expose] public def meanings : DependentVector Meaning :=
  .cons ((admitted 0).output_equivalent_exact_ofObservation 0 (observations.get 0))
    (.cons stationaryMeaning .nil)

/-- The only missing constant-source factor has its complete original saved-observation constructor equation. -/
private theorem bottom_original : meanings.get 0 =
    (admitted 0).output_equivalent_exact_ofObservation 0 (observations.get 0) := by rfl

/-- The stationary-left factor remains the entire actual old paid comparison rather than a repeated constructor. -/
private theorem stationary_original : HEq (meanings.get 1)
    SurfaceReference.Triangle.Raw.Aggregate.sideZero := by rfl

/-- Both factor branches retain the exact new bottom constructor and the actual supplied old left controller. -/
private theorem meanings_original : meanings =
    .cons ((admitted 0).output_equivalent_exact_ofObservation 0 (observations.get 0))
      (.cons stationaryMeaning .nil) := by rfl

/-- Read the same actual physical north and reversed-top heads as their ordered two-source output. -/
@[expose] public def output : CoherentNamed := CoherentNamed.add (Physical.heads 0)
  (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0))

/-- The reduced word retains exactly its two genuine original programme source operands. -/
private theorem output_original : output = RefinementProgram.outputSum
    [Physical.programs.get 0, Physical.programs.get 2] :=
  congrArg₂ CoherentNamed.add (Physical.observations.get 0).output_original
    (congrArg₂ CoherentNamed.add (Physical.observations.get 2).output_original rfl)

/-- The original stationary-left source can be removed only after its actual coefficient/primitive payment. -/
private def leftRemoved : NamedEquivalent
    (CoherentNamed.add (Physical.heads 3) (CoherentNamed.Coherence.exact 0)).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Add.coherentAdd_zero_right (Physical.heads 3)).trans (meanings.get 1)

/-- Preserve the actual nonconstant reversed-top source while removing only the paid stationary-left tail. -/
private def topRetained : NamedEquivalent Physical.tail.name
    (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0)).name :=
  Congruence.coherentAdd_respects (Physical.heads 2) (Physical.heads 2)
    (CoherentNamed.add (Physical.heads 3) (CoherentNamed.Coherence.exact 0))
    (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl (Physical.heads 2).name) leftRemoved

/-- The bottom source is removed by its true zero coefficient payment, with the top source still retained. -/
private def connectorRemoved : NamedEquivalent Physical.connectors.name
    (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0)).name :=
  (Congruence.coherentAdd_respects (Physical.heads 1) (CoherentNamed.Coherence.exact 0)
    Physical.tail (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0))
    (meanings.get 0) topRetained).trans
      (Add.coherentAdd_zero_left (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0)))

/-- Both actual paid zero sources contract the old four-source word to these same two retained source heads. -/
public def wordRemoved : NamedEquivalent Physical.output.name output.name :=
  Congruence.coherentAdd_respects (Physical.heads 0) (Physical.heads 0)
    Physical.connectors (CoherentNamed.add (Physical.heads 2) (CoherentNamed.Coherence.exact 0))
    (NamedEquivalent.refl (Physical.heads 0).name) connectorRemoved

/-- The original physical north plus genuine reversed-top source is compared to the SAME retained Trace source. -/
@[expose]
public def compared : NamedEquivalent output.name Physical.frame.name := wordRemoved.symm.trans Physical.compared

/-- The complete physical/top-to-Trace payment keeps the actual constant-source factors and prior paid comparison. -/
private theorem compared_original : compared = wordRemoved.symm.trans Physical.compared := by rfl


end Coframe.North.Angular.Source.Zero

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
