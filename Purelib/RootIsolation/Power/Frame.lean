module

public import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.RootIsolation.Power.Localization
public import Purelib.RootIsolation.Power.Track.Value
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Tail
import Purelib.Data.Vector.Basic

open Purelib.RootIsolation.Residual

/-!
# Complete retained occurrence frames of nonzero power roots

The shared finite occurrence-frame interface retains every original isolated
power-root track. One original elimination and complete isolation preparation
serve all classifications. A queried original winding track is compared to
its selected original frame occurrence through its actual root program.
-/

public section

namespace Purelib.RootIsolation.Power

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

/-- An original power-root occurrence retaining its actual ambient box and complete winding track. -/
abbrev Occurrence (parameter : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) :=
  (ambient : Geometry.Rational.Box) × Power.Track parameter degree ambient

namespace Occurrence

variable {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}

/-- Read the original occurrence's same division-safe root program. -/
@[expose] def value (nonzero : parameter ≠ 0) (occurrence : Occurrence parameter degree) : CoherentNamed :=
  Track.root nonzero occurrence.2

/-- The original occurrence's root program satisfies its same displayed natural power equation. -/
def equation (nonzero : parameter ≠ 0) (occurrence : Occurrence parameter degree) :
    NamedEquivalent (Name.Coherent.Power.namedPower (occurrence.value nonzero) degree.value).name
      (CoherentNamed.Coherence.exact parameter).name := by
  have positive := Name.Coherent.Power.positivePower_equivalent_namedPower (occurrence.value nonzero) (degree.value - 1)
  rw [Nat.sub_add_cancel degree.positive] at positive
  exact positive.symm.trans (Track.root_power nonzero occurrence.2)

/-- Retain the original occurrence name using the certificate's actual cached approximation.

The original base index clamps that same approximation, and the original
apartify operation produces its division-safe value. Its operational
comparison retains both the actual certificate name and this actual value;
no canonical root approximation is constructed as a comparison target.
-/
def prepareValue {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    (nonzero : parameter ≠ 0) (occurrence : Occurrence parameter degree)
    (certificate : CoherentRoot.CertifiedName occurrence.2) :
    (value : {actual : CoherentNamed // actual = occurrence.value nonzero}) ×
      NamedEquivalent certificate.value.name value.val.name := by
  let source := certificate.approximation.tail occurrence.2.baseIndex
  have source_eq : source = occurrence.2.approximation :=
    congrArg (fun actual : Sequence.ApproximationData => actual.tail occurrence.2.baseIndex)
      certificate.approximation_eq
  let raw := CoherentNamed.ofApproximation source
  let value := Track.prepareRoot nonzero occurrence.2 source source_eq raw rfl
  let rawToSource : NamedEquivalent raw.name
      (CoherentNamed.ofApproximation certificate.approximation).name :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (certificate.approximation.tail_equivalent occurrence.2.baseIndex)).symm
  let rawToCertificate : NamedEquivalent raw.name certificate.value.name :=
    rawToSource.transport rfl (congrArg (fun actual : CoherentNamed => actual.name)
      certificate.value_approximation.symm)
  let valueToRaw := Track.root_equivalent_raw_of_values nonzero occurrence.2
    source source_eq raw rfl value.val value.property
  exact ⟨value, (valueToRaw.trans rawToCertificate).symm⟩

end Occurrence

/-- The shared finite occurrence frame at the original nonzero radicand and displayed root degree. -/
abbrev Frame {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree) :=
  RootOwnerFrames.OccurrenceFrame (Occurrence parameter degree) (fun occurrence => (occurrence.value nonzero).name)
    degree.value

namespace Frame

variable {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
  {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}

/-- Materialize the original complete isolation tracks once from their same retained preparation. -/
@[expose] def ownersOfPreparation
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)) :
    Data.Vector (Occurrence parameter degree) degree.value :=
  let output := prepared.output
  Vector.Basic.vectorOfFn fun index =>
    ⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree),
      output.trackAt (Fin.cast (Power.Gaussian.rootPolynomial_degree parameter degree).symm index)⟩

/-- Each retained occurrence is the same original isolated power-root track at its displayed degree index. -/
theorem ownersOfPreparation_eq
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (index : Fin degree.value) :
    ownersOfPreparation prepared index =
      ⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree),
        Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index⟩ := by
  rw [ownersOfPreparation, Vector.Basic.vectorOfFn_apply, prepared.output_eq]
  rfl

/-- Classify an original power-root track against the same prepared complete occurrence bank.

The original root program supplies the power equation and geometric
samples. Selection reuses the retained elimination and isolation, returning
the original degree index and a whole-program comparison to that same
stored occurrence without rebuilding a second frame.
-/
def selectFromPreparation
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (owners : Data.Vector (Occurrence parameter degree) degree.value)
    (owners_eq : ∀ index, owners index = ownersOfPreparation prepared index)
    (occurrence : Occurrence parameter degree) :
    RootOwnerFrames.NameSelection
      (fun index => ((owners index).value nonzero).name) (occurrence.value nonzero).name := by
  let source := GeometricApproximation.ofNamed (occurrence.value nonzero).name
  let sampled := (Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation source.toApproximation)
    (occurrence.value nonzero) (GeometricApproximation.ofNamed_equivalent (occurrence.value nonzero).name)
      degree.value).trans (occurrence.equation nonzero)
  let selected := Localization.selectRoot nonzero degree atLeastTwo prepared source sampled
  let index := Localization.ownerIndex selected
  let retained := prepared.ownerTrack selected.1.2.owner
  have cached : owners index =
      ⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree),
        retained⟩ :=
    (owners_eq index).trans ((ownersOfPreparation_eq prepared index).trans
      (congrArg (fun track =>
        (⟨Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
            (Power.Gaussian.rootPolynomial parameter degree),
          track⟩ : Occurrence parameter degree)) (Localization.ownerTrack_eq_isolatedTrack selected).symm))
  have raw := Sequence.Name.Equivalence.approximationEquivalent_toNamed selected.2
  have target : NamedEquivalent ((owners index).value nonzero).name (CoherentRoot.named retained).name := by
    rw [cached]
    exact Track.root_equivalent_named nonzero retained
  exact ⟨index, (GeometricApproximation.ofNamed_equivalent (occurrence.value nonzero).name).symm.trans
    (raw.trans target.symm)⟩

/-- Construct the complete original power-root occurrence frame from one retained preparation.

The materialized original tracks are separated, so their actual root
programs distinguish their original indices. Every queried winding track
is classified by the same cached original isolation and elimination.
-/
def ofPreparation
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)) :
    Frame nonzero degree :=
  let owners := ownersOfPreparation prepared
  { owners := owners
    distinguish := fun first second equivalent => by
      by_cases same : first = second
      · exact same
      · rw [ownersOfPreparation_eq prepared first, ownersOfPreparation_eq prepared second] at equivalent
        have separated := (Power.Isolation.isolationResult nonzero degree atLeastTwo).trackAt_pairwiseSeparated
          (Fin.cast (Power.Gaussian.rootPolynomial_degree parameter degree).symm first)
          (Fin.cast (Power.Gaussian.rootPolynomial_degree parameter degree).symm second)
          (fun equal => same (Fin.ext (congrArg
            (fun index : Fin (Power.Gaussian.rootPolynomial parameter degree).natDegree => index.val)
            equal)))
        exact (Track.root_not_equivalent_of_initial_separated nonzero _ _ separated equivalent).elim
    select := selectFromPreparation prepared owners (fun _ => rfl) }

/-- Each occurrence of the retained frame is its same materialized original preparation entry. -/
theorem ofPreparation_owner
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (index : Fin degree.value) :
    (ofPreparation prepared).owners index = ownersOfPreparation prepared index := by
  rfl

/-- Isolate and retain the complete nonzero power-root frame once for all later classification queries. -/
def ofParameter (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    Frame nonzero degree :=
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let prepared := Global.Assignment.Preparation.ofInput input
  ofPreparation prepared

/-- Positive separation of the actual retained initial boxes of different original frame occurrences. -/
@[expose] def InitialSeparated (frame : Frame nonzero degree) : Prop :=
  ∀ first second, first ≠ second →
    (frame.owners first).2.initial.box.Separated (frame.owners second).2.initial.box

/-- The frame constructed from the same retained complete isolation has separated original initial root boxes. -/
theorem ofPreparation_separated
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)) :
    InitialSeparated (ofPreparation prepared) := by
  intro first second different
  change (ownersOfPreparation prepared first).2.initial.box.Separated
    (ownersOfPreparation prepared second).2.initial.box
  rw [ownersOfPreparation_eq prepared first, ownersOfPreparation_eq prepared second]
  exact (Power.Isolation.isolationResult nonzero degree atLeastTwo).trackAt_pairwiseSeparated _ _
    (fun equal => different (Fin.ext (congrArg
      (fun index : Fin (Power.Gaussian.rootPolynomial parameter degree).natDegree => index.val) equal)))

/-- The automatically constructed original power frame retains positive separation of its original root boxes. -/
theorem ofParameter_separated (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ degree.value) : InitialSeparated (ofParameter nonzero degree atLeastTwo) :=
  ofPreparation_separated _

/-- Every actual original occurrence box is supported in the same coefficient-computed global root square. -/
@[expose] def Supported (frame : Frame nonzero degree) : Prop :=
  ∀ index, (frame.owners index).2.initial.box.Refines
    (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree))

/-- The original complete isolation supports all of its retained occurrence boxes in its own global root square. -/
theorem ofPreparation_supported
    (prepared : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo)) :
    Supported (ofPreparation prepared) := by
  intro index
  change (ownersOfPreparation prepared index).2.initial.box.Refines _
  rw [ownersOfPreparation_eq prepared index]
  exact (Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index).initial.refinesAmbient

/-- The automatically retained complete power frame keeps its original global root-box support. -/
theorem ofParameter_supported (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ degree.value) : Supported (ofParameter nonzero degree atLeastTwo) :=
  ofPreparation_supported _

/-- The original nonzero radicand certificate with its same complete retained power-root frame. -/
@[expose] def Realization (parameter : Gaussian.Basic.Canonical) (degree : Nat.Positive.RootDegree) : Type :=
  PSigma fun nonzero : parameter ≠ 0 => {frame : Frame nonzero degree // InitialSeparated frame ∧ Supported frame}

namespace Realization

/-- Transporting a retained frame along a parameter-coordinate equality preserves every original root-program name.

The displayed parameter map may evaluate the coordinate before realizing
its frame. Equality transport retains the same frame and sheet indices;
reading their names requires no root preparation or classification.
-/
theorem name_cast (parameterAt : Gaussian.Basic.Canonical → Gaussian.Basic.Canonical)
    {first last : Gaussian.Basic.Canonical} (same : first = last)
    (realized : Realization (parameterAt last) degree) (index : Fin degree.value) :
    (((same.symm ▸ realized : Realization (parameterAt first) degree).2.val.owners index).value
      (same.symm ▸ realized : Realization (parameterAt first) degree).1).name =
        ((realized.2.val.owners index).value realized.1).name := by
  cases same
  rfl

/-- The retained original frame has positively separated initial root boxes. -/
theorem separated (realized : Realization parameter degree) : InitialSeparated realized.2.val :=
  realized.2.property.1

/-- The retained original frame's initial root boxes keep their original coefficient-computed global support. -/
theorem supported (realized : Realization parameter degree) : Supported realized.2.val :=
  realized.2.property.2

/-- Construct the complete retained frame and keep its same original nonzero-radicand certificate. -/
@[expose] def ofParameter (nonzero : parameter ≠ 0) (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    Realization parameter degree :=
  ⟨nonzero, Frame.ofParameter nonzero degree atLeastTwo,
    Frame.ofParameter_separated nonzero degree atLeastTwo, Frame.ofParameter_supported nonzero degree atLeastTwo⟩

end Realization

/-- Classifying a stored original power-root track recovers its same original finite degree index. -/
theorem select_self (frame : Frame nonzero degree) (index : Fin degree.value) :
    (frame.select (frame.owners index)).index = index := RootOwnerFrames.OccurrenceFrame.select_self frame index

end Frame

end Purelib.RootIsolation.Power
