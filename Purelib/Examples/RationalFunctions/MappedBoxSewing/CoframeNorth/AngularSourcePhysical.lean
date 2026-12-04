module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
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

namespace Coframe.North.Angular.Source.Physical

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Jacobian.Boundary
open Jacobian.Boundary.PhysicalSources

/-- Retain the original physical programme beside the same increasing bottom and descending top/left occurrences. -/
@[expose] public def programs : VectorData RefinementProgram 4 :=
  .cons (PhysicalSources.source false 1).program (.cons (Boundary.programs.get 0)
    (.cons (Boundary.programs.get 2) (.cons (Boundary.programs.get 3) .nil)))

/-- The whole original programme indices and chronological signs have their complete cache-adoption equation. -/
private theorem programs_original : programs =
    .cons (PhysicalSources.source false 1).program (.cons (Boundary.programs.get 0)
      (.cons (Boundary.programs.get 2) (.cons (Boundary.programs.get 3) .nil))) := by rfl

/-- Adopt the same old physical observation and all three saved connector observations without another completion. -/
@[expose] public def observations : DependentVector fun side : Fin 4 => (programs.get side).Observation :=
  .cons (PhysicalSources.Relative.physicalObservations.get 1) (.cons (Boundary.observations.get 0)
    (.cons (Boundary.observations.get 2) (.cons (Boundary.observations.get 3) .nil)))

/-- Every complete physical/connector observation remains its actual supplied original value. -/
private theorem observations_original : observations =
    .cons (PhysicalSources.Relative.physicalObservations.get 1) (.cons (Boundary.observations.get 0)
      (.cons (Boundary.observations.get 2) (.cons (Boundary.observations.get 3) .nil))) := by rfl

/-- Read actual saved source heads in the physical, bottom, top, left order. -/
@[expose] public def heads (side : Fin 4) : CoherentNamed := (observations.get side).output

/-- Retain the original independently constructed Trace/form programme observation as the actual frame source. -/
public abbrev frameObservation := PhysicalSources.Relative.frameObservations.get 1

/-- Read that same original Trace source head without a programme/output factory. -/
public abbrev frame := frameObservation.output

/-- Read the same original relative head appearing in the genuine four-side boundary payment. -/
public abbrev relative := Boundary.heads 1

/-- The original paid coefficient split is adopted by its complete saved comparison value. -/
public abbrev split : NamedEquivalent (heads 0).name (CoherentNamed.add frame relative).name :=
  (PhysicalSources.Relative.comparisons.get 1).2

/-- Complete original comparison retention includes its actual physical, Trace and relative input owners. -/
private theorem split_original : HEq split ((PhysicalSources.Relative.comparisons.get 1).2) := by rfl

/-- Retain only the unavailable proper tail formed from the same saved top and stationary-left source heads. -/
@[expose] public def tail : CoherentNamed :=
  CoherentNamed.add (heads 2) (CoherentNamed.add (heads 3) (CoherentNamed.Coherence.exact 0))

/-- Retain the original signed connector correction, including both bottom and reversed top sources. -/
@[expose] public def connectors : CoherentNamed := CoherentNamed.add (heads 1) tail

/-- Construct the missing physical corrected word from its same physical head and retained connector correction. -/
@[expose] public def output : CoherentNamed := CoherentNamed.add (heads 0) connectors

/-- The retained output folds exactly those same four original programme occurrences in their original sign order. -/
private theorem output_original : output = RefinementProgram.outputSum
    [programs.get 0, programs.get 1, programs.get 2, programs.get 3] :=
  congrArg₂ CoherentNamed.add (observations.get 0).output_original
    (congrArg₂ CoherentNamed.add (observations.get 1).output_original
      (congrArg₂ CoherentNamed.add (observations.get 2).output_original
        (congrArg₂ CoherentNamed.add (observations.get 3).output_original rfl)))

/-- The old complete boundary fold is the same source word with its relative head in the second position. -/
private theorem boundary_word : Boundary.output = CoherentNamed.add (heads 1) (CoherentNamed.add relative tail) := by
  rfl

/-- Adopt the actual finite Green boundary payment by exact word ownership, without any geometric-turn inference. -/
private def boundaryZero : NamedEquivalent
    (CoherentNamed.add (heads 1) (CoherentNamed.add relative tail)).name
    (CoherentNamed.Coherence.exact 0).name :=
  Eq.ndrec (motive := fun source => NamedEquivalent source (CoherentNamed.Coherence.exact 0).name)
    Boundary.zeroMeaning (congrArg (fun value : CoherentNamed => value.name) boundary_word)

/-- Actual associative and commutative source operations preserve the paid boundary word and both connector signs. -/
public def relativeZero : NamedEquivalent (CoherentNamed.add relative connectors).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Add.coherentAdd_assoc relative (heads 1) tail).symm.trans
    ((Congruence.coherentAdd_respects (CoherentNamed.add relative (heads 1))
      (CoherentNamed.add (heads 1) relative) tail tail
      (Add.coherentAdd_comm relative (heads 1)) (NamedEquivalent.refl tail.name)).trans
        ((Add.coherentAdd_assoc (heads 1) relative tail).trans boundaryZero))

/-- The original physical split and the genuine paid source boundary identify the corrected physical word with Trace. -/
@[expose] public def compared : NamedEquivalent output.name frame.name :=
  (Congruence.coherentAdd_respects (heads 0) (CoherentNamed.add frame relative) connectors connectors
    split (NamedEquivalent.refl connectors.name)).trans
    ((Add.coherentAdd_assoc frame relative connectors).trans
      ((Congruence.coherentAdd_respects frame frame (CoherentNamed.add relative connectors)
        (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl frame.name) relativeZero).trans
          (Add.coherentAdd_zero_right frame)))

/-- The compared value retains its original physical split, paid boundary word and signed correction factors. -/
private theorem compared_original : compared =
    (Congruence.coherentAdd_respects (heads 0) (CoherentNamed.add frame relative) connectors connectors
      split (NamedEquivalent.refl connectors.name)).trans
      ((Add.coherentAdd_assoc frame relative connectors).trans
        ((Congruence.coherentAdd_respects frame frame (CoherentNamed.add relative connectors)
          (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl frame.name) relativeZero).trans
            (Add.coherentAdd_zero_right frame))) := by rfl

/-- The original independent Trace head remains the original angular programme observation, with its real source. -/
private theorem frame_original : frame = angularObservations.get 1 :=
  PhysicalSources.Relative.frame_observation_head 1

/-- The corrected word's initial head is the same retained physical source observation, not a nominal replacement. -/
private theorem physical_original : heads 0 = Normalized.Output.physicalHead false 1 :=
  PhysicalSources.Relative.physical_observation_head 1

end Coframe.North.Angular.Source.Physical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
