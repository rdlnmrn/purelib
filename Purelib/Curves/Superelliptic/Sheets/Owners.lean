module

public import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.RootIsolation.Power.Localization
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Bijection.Search

/-!
# Original fibre-sheet owners of coherent curve readings

The original curve and exact unramified base point index each power-root
selection. One complete original isolation preparation supplies all entries,
with operational comparisons to the original curve sheet values.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Riemann.RootContinuation

/-- Fixed original fibre owners with whole-program comparisons for the retained finite family of curve readings.

The original curve, exact base point and same named readings remain indices.
Each selection retains its actual initial localization and complete original
owner track. The shared preparation keeps the original elimination and full
ordered isolation rather than creating an independent fibre family.
-/
@[expose] def Curve.FibreOwners {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (readings : Fin sheets → CoherentNamed) : Type :=
  let input := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  (prepared : Residual.Global.Assignment.Preparation input) ×
    ((index : Fin sheets) → prepared.RootSelection (GeometricApproximation.ofNamed (readings index).name))

namespace Curve.FibreOwners

variable {sheets : Nat} {curve : Curve sheets} {point : Gaussian.Basic.Canonical}
  {nonzero : curve.polynomial.eval point ≠ 0} {readings : Fin sheets → CoherentNamed}

/-- Select original fibre owners from the same readings' actual curve equations, sharing one complete preparation.

Each original power equation is transported to the same named reading's
canonical geometric samples. The dependent bank is materialized before its
entry function, so all selections reuse the original elimination and isolation.
-/
def ofReadings (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) (readings : Fin sheets → CoherentNamed)
    (equations : ∀ index, NamedEquivalent (Name.Coherent.Power.positivePower (readings index) (sheets - 1)).name
      (CoherentNamed.Coherence.exact (curve.polynomial.eval point)).name) :
    curve.FibreOwners point nonzero readings := by
  let input := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  let prepared := Residual.Global.Assignment.Preparation.ofInput input
  let bank := Vector.DependentVector.ofFn fun index : Fin sheets =>
    let source := GeometricApproximation.ofNamed (readings index).name
    let original := Name.Coherent.Power.positivePower_equivalent_namedPower (readings index) (sheets - 1)
    have count : sheets - 1 + 1 = sheets := Nat.sub_add_cancel ((show 1 ≤ 2 by decide).trans curve.sheetsAtLeastTwo)
    have powers : NamedEquivalent (Name.Coherent.Power.namedPower (readings index) sheets).name
        (CoherentNamed.Coherence.exact (curve.polynomial.eval point)).name := by
      rw [count] at original
      exact original.symm.trans (equations index)
    let sampled := (Name.Coherent.Power.namedPower_respects
      (CoherentNamed.ofApproximation source.toApproximation) (readings index)
      (GeometricApproximation.ofNamed_equivalent (readings index).name) sheets).trans powers
    Power.Localization.selectRoot nonzero curve.rootDegree curve.sheetsAtLeastTwo prepared source sampled
  exact ⟨prepared, fun index => bank.get index⟩

/-- Read the complete same fixed original isolation track selected for this curve reading. -/
@[expose] def ownerTrack (owners : curve.FibreOwners point nonzero readings) (index : Fin sheets) :=
  owners.1.ownerTrack (owners.2 index).1.2.owner

/-- The retained original curve reading agrees with its fixed original owner's complete root-name program. -/
def equivalent (owners : curve.FibreOwners point nonzero readings) (index : Fin sheets) :
    NamedEquivalent (readings index).name (CoherentRoot.named (owners.ownerTrack index)).name :=
  (GeometricApproximation.ofNamed_equivalent (readings index).name).symm.trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed (owners.2 index).2)

/-- Reindex the original selected isolation owner by its original curve sheet count. -/
@[expose] def index (owners : curve.FibreOwners point nonzero readings) (readingIndex : Fin sheets) : Fin sheets :=
  let input := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  let count := input.isolation.tracks_length.trans
    (Polynomial.Power.Gaussian.rootPolynomial_degree (curve.polynomial.eval point) curve.rootDegree)
  Fin.cast count (owners.2 readingIndex).1.2.owner.owner

/-- The cached fixed original owner is the original isolation track at its transported curve-sheet index. -/
theorem ownerTrack_eq_isolation (owners : curve.FibreOwners point nonzero readings) (readingIndex : Fin sheets) :
    owners.ownerTrack readingIndex =
      ((Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo).isolation.trackAt
        (Fin.cast (Polynomial.Power.Gaussian.rootPolynomial_degree (curve.polynomial.eval point)
          curve.rootDegree).symm (owners.index readingIndex))) := by
  rw [ownerTrack, Residual.Global.Assignment.Preparation.ownerTrack_eq]
  apply congrArg (fun ownerIndex =>
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo).isolation.tracks.get ownerIndex)
  apply Fin.ext
  rfl

/-- Each actual curve reading agrees operationally with its same original constructed sheet value. -/
def sheetEquivalent (owners : curve.FibreOwners point nonzero readings) (readingIndex : Fin sheets) :
    NamedEquivalent (readings readingIndex).name
      (curve.sheetValues point nonzero (owners.index readingIndex)).value.name := by
  have original := curve.sheetValues_isolation_equivalent point nonzero (owners.index readingIndex)
  have tracks := owners.ownerTrack_eq_isolation readingIndex
  have names : NamedEquivalent (CoherentRoot.named (owners.ownerTrack readingIndex)).name
      (CoherentRoot.named
        ((Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo).isolation.trackAt
          (Fin.cast (Polynomial.Power.Gaussian.rootPolynomial_degree (curve.polynomial.eval point)
            curve.rootDegree).symm (owners.index readingIndex)))).name := tracks ▸ NamedEquivalent.refl _
  exact (owners.equivalent readingIndex).trans (names.trans original.symm)

/-- Equivalent readings in the same original affine fibre select the same original sheet index.

Each selection retains its own localization and cache bank. The two
whole-program comparisons identify their original sheet values, whose
original owner separation rules out distinct sheet indices.
-/
theorem index_eq_of_equivalent {otherReadings : Fin sheets → CoherentNamed}
    (first : curve.FibreOwners point nonzero readings) (second : curve.FibreOwners point nonzero otherReadings)
    (firstIndex secondIndex : Fin sheets)
    (equivalent : NamedEquivalent (readings firstIndex).name (otherReadings secondIndex).name) :
    first.index firstIndex = second.index secondIndex := by
  by_cases same : first.index firstIndex = second.index secondIndex
  · exact same
  · exact (curve.sheetValues_distinct point nonzero (first.index firstIndex) (second.index secondIndex) same
      ((first.sheetEquivalent firstIndex).symm.trans
        (equivalent.trans (second.sheetEquivalent secondIndex)))).elim

/-- Operationally distinct curve readings retain distinct original fibre sheet indices. -/
theorem index_injective (owners : curve.FibreOwners point nonzero readings)
    (distinct : ∀ first second, first ≠ second → NamedEquivalent (readings first).name (readings second).name → False) :
    Function.Injective owners.index := by
  intro first second same
  by_cases equal : first = second
  · exact equal
  · have sheetNames : NamedEquivalent
        (curve.sheetValues point nonzero (owners.index first)).value.name
        (curve.sheetValues point nonzero (owners.index second)).value.name := same ▸ NamedEquivalent.refl _
    exact (distinct first second equal
      ((owners.sheetEquivalent first).trans (sheetNames.trans (owners.sheetEquivalent second).symm))).elim

/-- Distinct retained curve readings cover the complete original fibre through an executable sheet bijection.

The original power degree identifies the finite source and target counts.
Whole-program sheet comparison makes the original owner map injective;
bounded preimage search constructs its inverse while retaining those same
original curve sheets and actual input readings.
-/
@[expose] def matching (owners : curve.FibreOwners point nonzero readings)
    (distinct : ∀ first second, first ≠ second → NamedEquivalent (readings first).name (readings second).name → False) :
    Fin.Bijection sheets sheets :=
  Fin.Bijection.ofInjectiveEndomap owners.index (owners.index_injective distinct)

/-- The retained fibre matching's forward map is exactly the original selected sheet index. -/
theorem matching_forward (owners : curve.FibreOwners point nonzero readings)
    (distinct : ∀ first second, first ≠ second → NamedEquivalent (readings first).name (readings second).name → False)
    (index : Fin sheets) : (owners.matching distinct).forward index = owners.index index := rfl

end Curve.FibreOwners

end Purelib.Curves.Superelliptic
