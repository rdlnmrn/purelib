module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalReversal
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalAttachment

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceZero

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourcePhysical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the same forward top observation now genuinely admitted at the adjacent corner's original bottom edge. -/
private abbrev nextObservation := Horizontal.Attachment.observation

/-- The actual next bottom's productive source is the same retained complete observation head. -/
private abbrev next := nextObservation.output

/-- Remove only the exact additive-zero tail of the already paid original physical/top word. -/
private def topCompared : NamedEquivalent (CoherentNamed.add (heads 0) (heads 2)).name frame.name :=
  (Congruence.coherentAdd_respects (heads 0) (heads 0)
    (CoherentNamed.add (heads 2) (CoherentNamed.Coherence.exact 0)) (heads 2)
    (NamedEquivalent.refl (heads 0).name) (Add.coherentAdd_zero_right (heads 2))).symm.trans Zero.compared

/-- Retain the same genuinely paid reverse-substitution factor at the two actual neighboring source occurrences. -/
private def nextZero : NamedEquivalent (CoherentNamed.add (heads 2) next).name
    (CoherentNamed.Coherence.exact 0).name := Horizontal.Attachment.cancellation

/-- The original physical north source is the sum of its actual Trace and adjacent coframe connector sources.

The original physical/top-to-Trace payment and true reverse-FTC factor are
composed with their saved inputs. The adjacent programme is admitted by
the entire original polynomial curve and its derivatives; neither a turn
identity nor a zero-source premise replaces the source payments.
-/
private def nextCompared : NamedEquivalent (heads 0).name (CoherentNamed.add frame next).name :=
  (Add.coherentAdd_zero_right (heads 0)).symm.trans
    ((Congruence.coherentAdd_respects (heads 0) (heads 0) (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.add (heads 2) next) (NamedEquivalent.refl (heads 0).name) nextZero.symm).trans
      ((Add.coherentAdd_assoc (heads 0) (heads 2) next).symm.trans
        (Congruence.coherentAdd_respects (CoherentNamed.add (heads 0) (heads 2)) frame next next
          topCompared (NamedEquivalent.refl next.name))))

/-- The new source comparison preserves the exact original factors and their ordered composition. -/
private theorem nextCompared_original : nextCompared =
    (Add.coherentAdd_zero_right (heads 0)).symm.trans
      ((Congruence.coherentAdd_respects (heads 0) (heads 0) (CoherentNamed.Coherence.exact 0)
        (CoherentNamed.add (heads 2) next) (NamedEquivalent.refl (heads 0).name) nextZero.symm).trans
        ((Add.coherentAdd_assoc (heads 0) (heads 2) next).symm.trans
          (Congruence.coherentAdd_respects (CoherentNamed.add (heads 0) (heads 2)) frame next next
            topCompared (NamedEquivalent.refl next.name)))) := by rfl

/-- Retain both original completed payments as whole input values rather than replaying either construction. -/
private def retainedFactors := (Zero.compared, Horizontal.Attachment.cancellation)

/-- The physical-source payment consumes the same two complete retained controller values. -/
private theorem retainedFactors_original : retainedFactors =
    (Zero.compared, Horizontal.Attachment.cancellation) := by rfl

/-- Retain the actual original whole physical observation and its saved comparison together. -/
private def retainedPhysical :=
  (Jacobian.Boundary.PhysicalSources.Relative.physicalObservations.get 1,
    (Jacobian.Boundary.PhysicalSources.Relative.physicalObservations.get 1).comparison)

/-- Retain the actual original Trace observation and its saved comparison independently of the neighbor. -/
private def retainedTrace := (frameObservation, frameObservation.comparison)

/-- The next source owner and its existing complete controller remain the exact saved forward-top observation. -/
private def retainedNext := (nextObservation, nextObservation.comparison)

/-- Complete observation retention includes the actual geometric stream and output-comparison pointer. -/
private theorem retainedNext_original : HEq retainedNext
    (Horizontal.Reversal.observation, Horizontal.Reversal.observation.comparison) := by rfl


end Coframe.North.Angular.Source.Physical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
