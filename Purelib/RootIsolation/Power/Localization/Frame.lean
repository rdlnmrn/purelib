module

public import Purelib.RootIsolation.Power.Localization
public import Purelib.RootIsolation.Power.Frame
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box

open Purelib.RootIsolation.Residual

/-!
# Retained localized power roots in a supplied occurrence frame

The original selected owner track is transported only along an exact
radicand equality. The supplied target frame classifies that same track;
both original programs and their finite comparisons remain separate.
-/

namespace Purelib.RootIsolation.Power.Localization

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Riemann.RootContinuation
open RootOwnerFrames (NameSelection)

variable {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
  {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}
  {prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)}
  {source : GeometricApproximation}

/-- Read the same original selected winding track as a power-root occurrence. -/
public def occurrence
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (selected : prepared.RootSelection source) : Occurrence parameter degree :=
  ⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Polynomial.Power.Gaussian.rootPolynomial parameter degree),
    prepared.ownerTrack selected.1.2.owner⟩

/-- The selected occurrence is the original ambient and selected owner track. -/
public theorem occurrence_eq
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (selected : prepared.RootSelection source) :
    occurrence prepared selected =
      (⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
        (Polynomial.Power.Gaussian.rootPolynomial parameter degree),
        prepared.ownerTrack selected.1.2.owner⟩ : Occurrence parameter degree) := (rfl)

/-- The original localization comparison reads the selected occurrence's same raw track program. -/
public def occurrence_rawComparison
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (selected : prepared.RootSelection source) :
    Equivalent source.toApproximation (CoherentRoot.approximation (occurrence prepared selected).2) :=
  selected.2

/-- Transport the same selected occurrence to an exactly equal displayed radicand. -/
def occurrenceAt (original : Occurrence parameter degree)
    {site : Gaussian.Basic.Canonical} (same : parameter = site) : Occurrence site degree :=
  Eq.mp (congrArg (fun value : Gaussian.Basic.Canonical => Occurrence value degree) same) original

/-- Radicand transport preserves the name of the same selected original power-root track. -/
theorem occurrenceAt_name (original : Occurrence parameter degree)
    {site : Gaussian.Basic.Canonical} (same : parameter = site) (siteNonzero : site ≠ 0) :
    ((occurrenceAt original same).value siteNonzero).name = (original.value nonzero).name := by
  cases same
  rfl

/-- The retained source program agrees with its same selected division-safe occurrence.

The saved whole-program localization comparison is composed with the
original power-track division preparation. The supplied occurrence retains
the original ambient and track as values; scalar sample transport reuses
the saved localization comparison without reading the owner track again.
-/
def occurrence_equivalent
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (selected : prepared.RootSelection source) (original : Occurrence parameter degree)
    (saved : original = occurrence prepared selected) :
    NamedEquivalent source.toApproximation.toNamed (original.value nonzero).name :=
  let comparison := selected.2.withSamples source.toApproximation (CoherentRoot.approximation original.2)
    (fun _ => rfl) (by cases saved; intro stage; rfl)
  comparison.toNamed.trans (Power.Track.root_equivalent_named nonzero original.2).symm

/-- Classify a retained localized root in an actual supplied equal-radicand frame.

One original occurrence is retained before its selected track is transported. One target classification
retains its actual sheet index and its full program comparison, composed
with the source's already retained localization comparison.
-/
public def selectFrame
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (selected : prepared.RootSelection source)
    {site : Gaussian.Basic.Canonical} (same : parameter = site) {siteNonzero : site ≠ 0}
    (frame : Frame siteNonzero degree) :
    NameSelection (fun index => ((frame.owners index).value siteNonzero).name) source.toApproximation.toNamed :=
  let original := occurrence prepared selected
  let found := frame.select (occurrenceAt original same)
  ⟨found.index, ((occurrence_equivalent prepared selected original rfl).transport rfl
    (occurrenceAt_name original same siteNonzero).symm).trans found.equivalent⟩

/-- Equal retained target-name indices recover the same original localized owner.

The supplied classifications compare both actual source programs with one
same target name. Original localization stability then identifies their
original isolation owners; no second localization is performed.
-/
public theorem ownerIndex_eq_of_frameIndex_eq {firstSource lastSource : GeometricApproximation}
    (first : prepared.RootSelection firstSource) (last : prepared.RootSelection lastSource)
    {count : Nat} {names : Fin count → Name.Basic.Named}
    (firstAt : NameSelection names firstSource.toApproximation.toNamed)
    (lastAt : NameSelection names lastSource.toApproximation.toNamed)
    (same : firstAt.index = lastAt.index) : ownerIndex first = ownerIndex last := by
  have inputs : NamedEquivalent firstSource.toApproximation.toNamed lastSource.toApproximation.toNamed :=
    firstAt.equivalent.trans
      (lastAt.equivalent.transport rfl (congrArg names same.symm)).symm
  have owners := Global.Assignment.Preparation.RootSelection.owner_eq_of_equivalent first last
    (GeometricApproximation.equivalent_of_named firstSource lastSource inputs)
  apply Fin.ext
  exact congrArg (fun index => index.val) owners

end Purelib.RootIsolation.Power.Localization
