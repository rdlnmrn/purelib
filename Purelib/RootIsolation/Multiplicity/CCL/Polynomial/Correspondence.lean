module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.Comparison
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Name
import Purelib.Data.List.Map

/-!
# Comparing an original root to polynomial root sites

Each finite comparison retains the original root sidecar, the original bank
index and admission, and the computed algebraic comparison cache. The finite
scan reports agreement with one retained site or records that every listed
site was compared and rejected. It does not assert that the bank is complete
for arbitrary roots of the source polynomial.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex rootIndices mem_rootIndices)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance

/-- Compare one original root sidecar with one actual indexed bank admission.

The comparison retains both original sidecars, the original bank index and
the actual intrinsic or materialized difference cache. -/
def compareSite {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) (index : RootIndex result) :
    Algebraic.Sidecar.Compared (Algebraic.Sidecar.ofRoot root)
      (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result index))) :=
  (Algebraic.Sidecar.ofRoot root).compare
    (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result index)))

/-- One original dependent bank index and its retained comparison to the supplied root owner. -/
abbrev Site {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) :=
  (index : RootIndex result) ×
    Algebraic.Sidecar.Compared (Algebraic.Sidecar.ofRoot root)
      (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result index)))

/-- The complete displayed index enumeration with every actual comparison cached once. -/
def sites {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) : List (Site result root) :=
  (rootIndices result).map (fun index => ⟨index, compareSite result root index⟩)

/-- Each original bank index occurs with its actual comparison in the retained finite enumeration. -/
theorem site_mem {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) (index : RootIndex result) :
    (⟨index, compareSite result root index⟩ : Site result root) ∈ sites result root :=
  Purelib.Data.List.Map.mem_map.mpr ⟨index, mem_rootIndices result index, rfl⟩

/-- One retained site and an operational agreement with that exact original admission. -/
abbrev Match {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) :=
  (site : Site result root) × NamedEquivalent channel.name (Admission.ofResult result site.1).channel.name

/-- Find the first matching site in a supplied finite list of already retained comparisons.

The successful result keeps the same complete compared record. An absent
result concerns only the supplied list and does not claim global nonexistence. -/
def firstMatch {polynomial : CoefficientPolynomial} {result : NonzeroResult polynomial}
    {channel : CoherentNamed} {root : PolynomialRoot.Sidecar channel} :
    List (Site result root) → Option (Match result root)
  | [] => none
  | ⟨index, compared⟩ :: remaining =>
      match compared.comparison with
      | .equal equivalent => some ⟨⟨index, compared⟩, equivalent⟩
      | .distinct _ _ => firstMatch remaining

/-- A successful finite scan returns one of its actual retained comparison entries. -/
theorem firstMatch_mem {polynomial : CoefficientPolynomial} {result : NonzeroResult polynomial}
    {channel : CoherentNamed} {root : PolynomialRoot.Sidecar channel} :
    ∀ (entries : List (Site result root)) (matched : Match result root),
      firstMatch entries = some matched → matched.1 ∈ entries
  | [], _, found => by cases found
  | ⟨index, compared⟩ :: remaining, matched, found => by
      change (match compared.comparison with
        | .equal equivalent => some ⟨⟨index, compared⟩, equivalent⟩
        | .distinct _ _ => firstMatch remaining) = some matched at found
      cases outcome : compared.comparison with
      | equal equivalent =>
        rw [outcome] at found
        have same := Option.some.inj found
        cases same
        exact List.Mem.head _
      | distinct prepared different =>
        rw [outcome] at found
        exact List.Mem.tail _ (firstMatch_mem remaining matched found)

/-- A failed finite scan rejects agreement at each actually retained list entry. -/
theorem firstMatch_none_excludes {polynomial : CoefficientPolynomial} {result : NonzeroResult polynomial}
    {channel : CoherentNamed} {root : PolynomialRoot.Sidecar channel} :
    ∀ (entries : List (Site result root)), firstMatch entries = none →
      ∀ entry, entry ∈ entries →
        ¬ Nonempty (NamedEquivalent channel.name (Admission.ofResult result entry.1).channel.name)
  | [], _, _, member => by cases member
  | ⟨index, compared⟩ :: remaining, absent, entry, member => by
      change (match compared.comparison with
        | .equal equivalent => some ⟨⟨index, compared⟩, equivalent⟩
        | .distinct _ _ => firstMatch remaining) = none at absent
      cases outcome : compared.comparison with
      | equal equivalent =>
        rw [outcome] at absent
        cases absent
      | distinct prepared different =>
        rw [outcome] at absent
        cases member with
        | head => exact different
        | tail _ retained => exact firstMatch_none_excludes remaining absent entry retained

/-- Compare every original bank index once and scan that same retained list for agreement.

The returned pair keeps the complete site list even when no match is found.
The answer is indexed by its exact scan of that list, so later consumers can
reuse every original comparison and failure certificate. -/
def search {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) :
    (entries : List (Site result root)) × { answer : Option (Match result root) // answer = firstMatch entries } :=
  let entries := sites result root
  ⟨entries, ⟨firstMatch entries, rfl⟩⟩

/-- The search retains the original complete index enumeration and its comparisons. -/
theorem search_sites {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) :
    (search result root).1 = sites result root := (rfl)

/-- A successful search retains the chosen site's exact original comparison entry. -/
theorem search_match_mem {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel) (matched : Match result root)
    (found : (search result root).2.val = some matched) : matched.1 ∈ (search result root).1 :=
  firstMatch_mem (search result root).1 matched ((search result root).2.property.symm.trans found)

/-- An absent search answer rejects agreement with every original indexed bank admission.

The conclusion concerns the displayed bank enumeration. It does not rule out
an independently owned root or establish a root-inventory completeness law. -/
theorem search_none_excludes {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (root : PolynomialRoot.Sidecar channel)
    (absent : (search result root).2.val = none) (index : RootIndex result) :
    ¬ Nonempty (NamedEquivalent channel.name (Admission.ofResult result index).channel.name) := by
  have noneAtSites : firstMatch (sites result root) = none := by
    exact (search result root).2.property.symm.trans absent
  exact firstMatch_none_excludes (sites result root) noneAtSites
    ⟨index, compareSite result root index⟩ (site_mem result root index)

/-- A matching site compares the original bank root name to the supplied original channel.

The index remains owned by the bank result; the selected root's independent
owner and its operational comparison are not replaced by that index. -/
def Match.rootNameEquivalent {polynomial : CoefficientPolynomial} {result : NonzeroResult polynomial}
    {channel : CoherentNamed} {root : PolynomialRoot.Sidecar channel} (matched : Match result root) :
    NamedEquivalent (Name.NonzeroResult.rootName result matched.1.1) channel.name :=
  (Admission.ofResult result matched.1.1).equivalent.trans matched.2.symm

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence
