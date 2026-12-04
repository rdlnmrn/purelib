module

public import Purelib.RootIsolation.Residual.Global.Clearance
public import Purelib.RootIsolation.Residual.Multiplicity
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Residual.Basic
import Purelib.Geometry.Rational.Box.Point
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Clearance from apart original multiplicity factors

Exact linear root readings and separated refinements of nonlinear owners
supply positive residual floors for the original ordered factors. Their
finite minimum and actual multiplicities give a uniform original-polynomial
floor on the shared region.
-/

public section

namespace Purelib.RootIsolation.Residual.Multiplicity.Clearance

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Minimum
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Dense.Gaussian.Squarefree (Decomposition)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Positive (PositiveEntry)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Residual.Basic
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Finite geometric avoidance of the exact original root data of a prepared factor. -/
abbrev FactorApart {entry : PositiveEntry} (factor : Factor entry) (region : Box) : Type :=
  match factor with
  | .linear _ data _ _ => PLift (¬ region.Contains data.point)
  | .higher _ prepared => Global.Clearance.ApartRefinements prepared region

/-- A finite exclusion witness gives a quantitative floor for the same original factor. -/
def ofFactor {entry : PositiveEntry} (factor : Factor entry) (region : Box)
    (apart : FactorApart factor region) : RegionClearance entry.part.polynomial region := by
  cases factor with
  | linear degree data inverseNorm inverseNorm_eq =>
    let separation := Box.Point.separationCertificateOfNotContains region data.point apart.down
    let factor := Factor.linear degree data inverseNorm inverseNorm_eq
    refine ⟨factor.threshold separation.gap, factor.threshold_positive separation.positive, ?_⟩
    intro sample inside
    apply le_of_not_gt
    intro small
    have localized : Factor.Localized (.linear degree data inverseNorm inverseNorm_eq) sample separation.gap :=
      factor.localize sample separation.positive small
    cases localized with
    | linear near => exact (not_lt_of_ge (separation.lower inside (Box.Point.pointBox_contains data.point))) near
  | higher _ prepared => exact Global.Clearance.ofApartRefinements prepared region apart

/-- Assemble clearance for the same original polynomial and its actual ordered multiplicity factors.

Every supplied avoidance witness refers to an original stored factor. Its
uniform floor contributes to a finite common floor; the original omitted
unit and exact total multiplicity scale that floor by the retained product law.
-/
def ofPreparation {polynomial : CoefficientPolynomial} {decomposition : Decomposition polynomial}
    (prepared : Preparation decomposition) (region : Box)
    (apart : (index : Fin prepared.entries.length) → FactorApart (prepared.factors.get index) region) :
    RegionClearance polynomial region := by
  let factor (index : Fin prepared.entries.length) := ofFactor (prepared.factors.get index) region (apart index)
  let floor := positiveMinimum (List.ofFn (fun index => (factor index).bound))
  have floorPositive : 0 < floor := by
    apply positiveMinimum_pos
    intro bound member
    rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨index, bound_eq⟩
    rewrite [← bound_eq]
    exact (factor index).positive
  have unitPositive : 0 < prepared.unitQuadrance :=
    (unitQuadrance_pos decomposition).trans_eq prepared.unitQuadrance_eq.symm
  refine ⟨prepared.unitQuadrance * floor ^ prepared.count,
    Arithmetic.mul_pos_direct unitPositive (Arithmetic.pow_pos_direct floorPositive _), ?_⟩
  intro point inside
  have factorLower (entry : PositiveEntry) (member : entry ∈ prepared.entries) :
      floor ≤ normSq (entry.part.polynomial.eval point) := by
    obtain ⟨index, valid, entry_eq⟩ := Purelib.Data.List.Membership.getElem_of_mem member
    let selected : Fin prepared.entries.length := ⟨index, valid⟩
    have readback : prepared.entries.get selected = entry := entry_eq
    rewrite [← readback]
    have member : (factor selected).bound ∈ List.ofFn (fun index => (factor index).bound) :=
      Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨selected, rfl⟩
    exact (positiveMinimum_le_of_mem member).trans ((factor selected).lower point inside)
  have productLower := power_le_normSq_positiveValue_of_all floor floorPositive.le prepared.entries point factorLower
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct productLower unitPositive.le
  rewrite [← prepared.count_eq, prepared.unitQuadrance_eq, prepared.entries_eq] at scaled
  rewrite [prepared.unitQuadrance_eq]
  exact scaled.trans_eq (residual_product_identity decomposition point).symm

end Purelib.RootIsolation.Residual.Multiplicity.Clearance

end
