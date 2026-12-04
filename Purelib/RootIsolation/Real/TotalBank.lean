module

public import Purelib.RootIsolation.Real.Bank
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.OriginalBankMatch
import Purelib.Approximation.Gaussian.Provenance.Algebraic.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Total real-axis root isolation boundary

Combines the fast 1D real-axis root isolator (`Real.tryIsolate`) with the
complete complex polynomial root bank (`Build.isolate` filtered for realness
via `Sidecar.compare owner owner.conj`) behind one total `TotalRealBank`
interface carrying a uniform `noRootAway` completeness theorem.
-/

public section

namespace Purelib.RootIsolation.Real

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex rootIndices mem_rootIndices)

set_option genInjectivity false in
/-- Retained bank provenance of a real root site, either from a 1D `RealBank` or a full complex `NonzeroResult`. -/
inductive TotalSiteSource (p : CoefficientPolynomial) : CoherentNamed → Type 2 where
  /-- A site isolated by the fast 1D real-axis bank. -/
  | real (bank : RealBank p) (index : bank.SiteIndex) :
      TotalSiteSource p (bank.siteAt index).channel
  /-- A site isolated by the full complex polynomial bank and certified real. -/
  | complex (bank : NonzeroResult p) (index : RootIndex bank)
      (admission : Admission bank index)
      (admission_eq : admission = Admission.ofResult bank index)
      (owner : Sidecar admission.channel)
      (owner_eq : owner = Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission admission)) :
      TotalSiteSource p admission.channel

constructive_injectivity TotalSiteSource

set_option genInjectivity false in
/-- One certified real root site of `p` returned by `isolateTotal`. -/
structure TotalRealSite (p : CoefficientPolynomial) : Type 2 where
  /-- The admitted coherent numerical channel. -/
  channel : CoherentNamed
  /-- Retained bank provenance (`real` 1D bank or `complex` fallback bank). -/
  source : TotalSiteSource p channel
  /-- Operational realness witness `channel ≃ conj channel`. -/
  real : NamedEquivalent channel.name channel.conj.name

constructive_injectivity TotalRealSite

namespace TotalRealSite

/-- Read the algebraic sidecar of this real root site. -/
def owner {p : CoefficientPolynomial} (site : TotalRealSite p) : Sidecar site.channel :=
  match site.channel, site.source with
  | _, .real bank index => (bank.siteAt index).owner
  | _, .complex _ _ _ _ own _ => own

/-- Read the operational `p(channel) = 0` certificate of this real root site. -/
def equation {p : CoefficientPolynomial} (site : TotalRealSite p) :
    NamedEquivalent (Horner.polynomialEval p site.channel).name (Coherence.exact 0).name :=
  match site.channel, site.source with
  | _, .real bank index => (bank.siteAt index).equation
  | _, .complex _ _ adm _ _ _ => adm.equation

/-- Read the exact algebraic multiplicity of this real root site. -/
def multiplicity {p : CoefficientPolynomial} (site : TotalRealSite p) : Nat :=
  match site.channel, site.source with
  | _, .real bank index => (bank.siteAt index).multiplicity
  | _, .complex _ _ adm _ _ _ => adm.multiplicity

/-- Read the optional higher-degree root view of this site. -/
def view? {p : CoefficientPolynomial} (site : TotalRealSite p) :
    Option (CertifiedName.View site.channel) :=
  match site.channel, site.source with
  | _, .real bank index => (bank.siteAt index).view?
  | _, .complex _ _ adm _ _ _ => adm.view?

/-- Read the optional exact rational provenance of this site. -/
def scalar? {p : CoefficientPolynomial} (site : TotalRealSite p) :
    Option (RationalSidecar site.channel) :=
  match site.channel, site.source with
  | _, .real bank index => (bank.siteAt index).scalar?
  | _, .complex _ _ adm _ _ _ => adm.scalar?

end TotalRealSite

set_option genInjectivity false in
/-- A total real-axis root bank for `p` over `span`, guaranteeing completeness via `noRootAway`. -/
structure TotalRealBank (p : CoefficientPolynomial) (span : Bounds) : Type 2 where
  /-- Finite list of certified real root sites of `p`. -/
  sites : List (TotalRealSite p)
  /-- No operationally real root of `p` strictly inside `span` can be strictly separated from every site. -/
  noRootAway : ∀ {r : CoherentNamed},
    NamedEquivalent r.name r.conj.name →
    Residual p r →
    RealOrder.Strict (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.lower)) r →
    RealOrder.Strict r (Coherence.exact (Gaussian.RationalEmbedding.realPoint span.upper)) →
    (∀ s ∈ sites, Nonempty (RealOrder.Strict r s.channel) ∨ Nonempty (RealOrder.Strict s.channel r)) →
    False

constructive_injectivity TotalRealBank

/-- Enumerate the first `k` sites of a `RealBank` as `TotalRealSite` values. -/
private def realBankSitesAux {p : CoefficientPolynomial} (bank : RealBank p) :
    (k : Nat) → k ≤ bank.sites.length → List (TotalRealSite p)
  | 0, _ => []
  | k + 1, hk =>
    let idx : bank.SiteIndex := ⟨k, hk⟩
    let s := bank.siteAt idx
    ⟨s.channel, .real bank idx, s.real⟩ :: realBankSitesAux bank k (Nat.le_of_succ_le hk)

/-- Every site index below `k` appears in `realBankSitesAux bank k hk`. -/
private theorem mem_realBankSitesAux {p : CoefficientPolynomial} (bank : RealBank p) :
    ∀ (k : Nat) (hk : k ≤ bank.sites.length) (idx : bank.SiteIndex),
      idx.val < k →
      ⟨(bank.siteAt idx).channel, .real bank idx, (bank.siteAt idx).real⟩ ∈
        realBankSitesAux bank k hk
  | 0, _, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | k + 1, hk, idx, hLt => by
    dsimp only [realBankSitesAux]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLt) with
    | inl hEq =>
      have hIdx : idx = ⟨k, hk⟩ := Fin.ext hEq
      subst hIdx
      exact List.Mem.head _
    | inr hPrev =>
      exact List.Mem.tail _ (mem_realBankSitesAux bank k (Nat.le_of_succ_le hk) idx hPrev)

/-- Every element of a list appears at some `Fin` index. -/
private theorem exists_fin_of_mem {α : Type u} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ i : Fin xs.length, xs[i.val]'i.isLt = x
  | [], h => by cases h
  | a :: as, h => by
    cases h with
    | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    | tail _ hm =>
      obtain ⟨i, hi⟩ := exists_fin_of_mem hm
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

/-- Filter a list of complex `NonzeroResult` root indices to those certified real by `Sidecar.compare`. -/
private def filterComplexReal {p : CoefficientPolynomial} (result : NonzeroResult p) :
    List (RootIndex result) → List (TotalRealSite p)
  | [] => []
  | idx :: rest =>
    let adm := Admission.ofResult result idx
    let own := Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission adm)
    match (Sidecar.compare own own.conj).comparison with
    | .equal realEq =>
      ⟨adm.channel, .complex result idx adm rfl own rfl, realEq⟩ :: filterComplexReal result rest
    | .distinct _ _ => filterComplexReal result rest

/-- Any complex root index in `indices` whose admitted channel is operationally real appears in `filterComplexReal`. -/
private theorem mem_filterComplexReal {p : CoefficientPolynomial} (result : NonzeroResult p)
    (idx : RootIndex result)
    (realEq : NamedEquivalent (Admission.ofResult result idx).channel.name
      (Admission.ofResult result idx).channel.conj.name) :
    ∀ indices : List (RootIndex result), idx ∈ indices →
      ∃ ts ∈ filterComplexReal result indices,
        ts.channel = (Admission.ofResult result idx).channel
  | [], h => by cases h
  | head :: tail, h => by
    dsimp only [filterComplexReal]
    cases h with
    | head =>
      cases hCmp : (Sidecar.compare
        (Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result idx)))
        (Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result idx))).conj).comparison with
      | equal eq => exact ⟨_, List.Mem.head _, rfl⟩
      | distinct _ diff => exact False.elim (diff ⟨realEq⟩)
    | tail _ hTail =>
      obtain ⟨ts, hIn, hCh⟩ := mem_filterComplexReal result idx realEq tail hTail
      cases (Sidecar.compare
        (Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result head)))
        (Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission (Admission.ofResult result head))).conj).comparison with
      | equal _ => exact ⟨ts, List.Mem.tail _ hIn, hCh⟩
      | distinct _ _ => exact ⟨ts, hIn, hCh⟩

/-- Total real-axis root isolation for any nonzero Gaussian polynomial `p` over `span`.

Runs the fast 1D real-axis isolator `Real.tryIsolate` first; only if it returns `none`
does it invoke the full complex polynomial bank `Build.isolate` and filter for realness
using `Sidecar.compare owner owner.conj`. -/
def isolateTotal (p : CoefficientPolynomial) (nonzero : p.isZero = false)
    (span : Bounds) (request : Option Rational := none) (fuel : Nat := 128) :
    TotalRealBank p span :=
  match hReal : tryIsolate p span fuel with
  | some bank =>
    { sites := realBankSitesAux bank bank.sites.length le_rfl
      noRootAway := fun {r} rReal res loIn hiIn sep =>
        tryIsolate_noRootAway p span fuel hReal rReal res loIn hiIn (fun s hm => by
          obtain ⟨idx, hIdx⟩ := exists_fin_of_mem hm
          have hMem := mem_realBankSitesAux bank bank.sites.length le_rfl idx idx.isLt
          have hS := sep _ hMem
          dsimp only at hS
          have hSiteEq : bank.siteAt idx = s := hIdx
          rwa [hSiteEq] at hS) }
  | none =>
    match hIso : Build.isolate p request with
    | .zeroNumerator hZero _ =>
      False.elim (Bool.noConfusion (nonzero.symm.trans hZero))
    | .nonzero result =>
      { sites := filterComplexReal result (rootIndices result)
        noRootAway := fun {r} rReal res _ _ sep => by
          let matched := Correspondence.matchIsolated result request hIso res
          let idx := matched.2.1
          let eq : NamedEquivalent r.name (Admission.ofResult result idx).channel.name := matched.2.2
          let siteReal : NamedEquivalent (Admission.ofResult result idx).channel.name
              (Admission.ofResult result idx).channel.conj.name :=
            eq.symm.trans (rReal.trans (CoherentNamed.conj_respects eq))
          obtain ⟨ts, hIn, hCh⟩ :=
            mem_filterComplexReal result idx siteReal (rootIndices result) (mem_rootIndices result idx)
          let eqTs : NamedEquivalent r.name ts.channel.name := hCh ▸ eq
          cases sep ts hIn with
          | inl hlt =>
            obtain ⟨lt⟩ := hlt
            exact (lt.replaceSecond eqTs.symm).2.val.false_of_self
          | inr hgt =>
            obtain ⟨gt⟩ := hgt
            exact (gt.replaceFirst eqTs.symm).2.val.false_of_self }

end Purelib.RootIsolation.Real
end
