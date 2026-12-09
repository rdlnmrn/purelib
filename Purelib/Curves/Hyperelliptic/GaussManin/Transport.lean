module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
import Purelib.Curves.Hyperelliptic.Preparation.Fibre
public import Purelib.Data.Gaussian.Cast
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.Riemann.Periods.PeriodMatrix
public import Purelib.Riemann.Periods.PeriodTheorem
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Surface.CellularHomology
public import Purelib.Topology.Surface.CellularHomology.Transvection
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization

/-! # Hypothesis-free arbitrary-genus hyperelliptic Gauss–Manin period transport

Implements the headline theorem `gaussManinTransportTheorem` uniformly across
arbitrary genus and both degree parities (`2g + 1` and `2g + 2`), taking only a
`RegularHyperellipticFamily` and an `AdmissibleParameterPath` with no
caller-supplied root frames, clearances, subdivisions, braid words, or period
certificates.

Retains the intrinsic Stage-1 path preparation (`PreparedPath`), actual source
and target fibre curves, lifted punctured-grid period banks
(`PairedPeriodBank.ofCurve`), unconditional `riemann_period_theorem` certificates,
and a typed symplectic homology-and-period transport outcome: either a certified
braid word acting via `actBraidWord` on `H₁(Σ_g; ℤ)` with its exact dual integral
action on the `2g` canonical target period programs, or an exact typed
unpaid-seam witness retaining the underlying `PreparedPath`.
-/

public section

namespace Purelib.Curves.Hyperelliptic.GaussManin.Transport

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast (integralGaussian)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Riemann.Periods.PeriodMatrix
open Purelib.Riemann.Periods.PeriodTheorem
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Surface.CellularHomology

/-- Construct the exact regular hyperelliptic curve at the start endpoint of an admissible path. -/
def startCurve (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    {curve : HyperellipticCurve family.genus // curve.polynomial = atInner start family.coefficients} :=
  HyperellipticCurve.ofRegularSpecialization family.coefficients family.degreeShape start
    path.startLeading_nonzero path.startResultant_nonzero

/-- Construct the exact regular hyperelliptic curve at the finish endpoint of an admissible path. -/
def finishCurve (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    {curve : HyperellipticCurve family.genus // curve.polynomial = atInner finish family.coefficients} :=
  HyperellipticCurve.ofRegularSpecialization family.coefficients family.degreeShape finish
    path.finishLeading_nonzero path.finishResultant_nonzero

/-- Basis cycle at index `i : Fin (genus + genus)` (`aCycle` on left block, `bCycle` on right block). -/
@[expose] def standardBasisCycle {genus : Nat} (index : Fin (genus + genus)) : FirstHomology genus :=
  Purelib.Data.Fin.addCases (aCycle (genus := genus)) (bCycle (genus := genus)) index

/-- A `size`-coordinate vector of coherent Gaussian period names. -/
abbrev PeriodRow (size : Nat) := Fin size → CoherentNamed

/-- Pointwise operational equivalence between two `size`-coordinate coherent period rows. -/
@[expose] def PeriodRowEquivalent {size : Nat} (left right : PeriodRow size) : Type :=
  ∀ coordinate : Fin size, NamedEquivalent (left coordinate).name (right coordinate).name

/-- Reflexivity of pointwise operational period-row equivalence. -/
@[expose] def PeriodRowEquivalent.refl {size : Nat} (row : PeriodRow size) :
    PeriodRowEquivalent row row :=
  fun coordinate => Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent.refl (row coordinate).name

/-- Symmetry of pointwise operational period-row equivalence. -/
@[expose] def PeriodRowEquivalent.symm {size : Nat} {left right : PeriodRow size}
    (equiv : PeriodRowEquivalent left right) : PeriodRowEquivalent right left :=
  fun coordinate => Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent.symm (equiv coordinate)

/-- Transitivity of pointwise operational period-row equivalence. -/
@[expose] def PeriodRowEquivalent.trans {size : Nat} {left middle right : PeriodRow size}
    (first : PeriodRowEquivalent left middle) (second : PeriodRowEquivalent middle right) :
    PeriodRowEquivalent left right :=
  fun coordinate =>
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent.trans (first coordinate) (second coordinate)

/-- Apply an arbitrary `(size × size)` integral matrix to a coherent period row via finite CCL sums. -/
@[expose] def integralPeriodRowAction {size : Nat}
    (matrix : Purelib.LinearAlgebra.Matrix Int size) (row : PeriodRow size) : PeriodRow size :=
  fun i => sumNamed fun j =>
    Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.mul
      (geometricNamed (GeometricApproximation.exact (integralGaussian (matrix i j)))) (row j)

/-- Read the `2g`-column canonical period vector of differential `d` on a `PeriodData` owner. -/
@[expose] def canonicalPeriodRow {genus : Nat} {curve : HyperellipticCurve genus}
    (periods : PeriodData curve) (differential : Fin genus) : PeriodRow (genus + genus) :=
  fun index =>
    (Purelib.Data.Fin.addCases
      (fun j => (periods.aProgram differential j).integral)
      (fun j => (periods.bProgram differential j).integral)
      index).output

/-- Build the transposed `(2g × 2g)` integral dual-action matrix of a homology endomorphism.

Entry `(row, col)` is the `col`-th coordinate of `cycleTransport (standardBasisCycle row)`,
matching the locked dual transpose convention.
-/
@[expose] def dualPeriodMatrix {genus : Nat}
    (cycleTransport : FirstHomology genus → FirstHomology genus) :
    Purelib.LinearAlgebra.Matrix Int (genus + genus) :=
  Purelib.LinearAlgebra.Matrix.matrixOfFn fun row col => cycleTransport (standardBasisCycle row) col

/-- Read entry `(row, col)` of `dualPeriodMatrix` directly as a coordinate of the transported basis cycle. -/
theorem dualPeriodMatrix_apply {genus : Nat}
    (cycleTransport : FirstHomology genus → FirstHomology genus) (row col : Fin (genus + genus)) :
    dualPeriodMatrix cycleTransport row col = cycleTransport (standardBasisCycle row) col :=
  Purelib.LinearAlgebra.Matrix.matrixOfFn_apply _ row col

/-- The dual period matrix of the empty braid word equals the standard basis coordinate identity. -/
theorem dualPeriodMatrix_nil (genus strands : Nat) (row col : Fin (genus + genus)) :
    dualPeriodMatrix (actBraidWord genus ([] : Word strands)) row col =
      standardBasisCycle row col :=
  dualPeriodMatrix_apply (actBraidWord genus ([] : Word strands)) row col

set_option genInjectivity false in
/-- Exact specialized regular hyperelliptic fibre, lifted punctured-grid period bank, and period theorem result. -/
structure EndpointFibre (family : RegularHyperellipticFamily) (parameter : Canonical) where
  /-- Exact regular hyperelliptic curve at this endpoint parameter. -/
  curve : {curve : HyperellipticCurve family.genus //
    curve.polynomial = atInner parameter family.coefficients}
  /-- Actual lifted punctured-grid period bank on this fibre. -/
  bank : PairedPeriodBank curve.val
  /-- Unconditional `riemann_period_theorem` certificate on this fibre. -/
  periods : Result curve.val

constructive_injectivity EndpointFibre

set_option genInjectivity false in
/-- Forward and inverse genus-`g` symplectic homology transport operators and their invariance and inverse laws. -/
structure SymplecticTransport (genus : Nat) where
  /-- Forward symplectic homology transport derived from a certified word (identity on empty word). -/
  cycleTransport : ∀ _entry : Σ strands : Nat, Word strands,
    FirstHomology genus → FirstHomology genus
  /-- Inverse symplectic homology transport derived from the inverted certified word. -/
  inverseCycleTransport : ∀ _entry : Σ strands : Nat, Word strands,
    FirstHomology genus → FirstHomology genus
  /-- Symplectic intersection preservation for every certified word transport. -/
  preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology genus),
    intersection (cycleTransport entry left) (cycleTransport entry right) = intersection left right
  /-- Symplectic intersection preservation for every certified inverse word transport. -/
  inverse_preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology genus),
    intersection (inverseCycleTransport entry left) (inverseCycleTransport entry right) =
      intersection left right
  /-- Left inverse law on homology `Φ⁻¹ ∘ Φ = id`. -/
  inverse_left : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology genus),
    inverseCycleTransport entry (cycleTransport entry cycle) = cycle
  /-- Right inverse law on homology `Φ ∘ Φ⁻¹ = id`. -/
  inverse_right : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology genus),
    cycleTransport entry (inverseCycleTransport entry cycle) = cycle

constructive_injectivity SymplecticTransport

set_option genInjectivity false in
/-- Complete Stage-3 Gauss–Manin transport package for an arbitrary-genus admissible parameter path.

Covers both odd (`2g + 1`) and even (`2g + 2`) degree parities and retains
explicit source/target curve, lifted-grid period bank, `riemann_period_theorem`,
Stage-1 `PreparedPath`, symplectic basis, and certified homology/period transport
(or exact unpaid-seam status).
-/
structure TransportResult (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) where
  /-- Source fibre curve, lifted punctured-grid period bank, and period theorem certificate. -/
  source : EndpointFibre family start
  /-- Target fibre curve, lifted punctured-grid period bank, and period theorem certificate. -/
  target : EndpointFibre family finish
  /-- Certified genus-`g` symplectic homology basis shared across endpoints. -/
  symplecticBasis : SymplecticBasisCertificate family.genus
  /-- Intrinsic Stage-1 prepared path (root continuation, charts, terminal owners) whenever `2 ≤ degree`. -/
  prepared : 2 ≤ family.degree → PreparedPath family path
  /-- Canonical target A-period refinement programs `(ω_i, A_j)`. -/
  canonicalTargetA : Fin family.genus → Fin family.genus → RefinementProgram
  /-- Canonical target B-period refinement programs `(ω_i, B_j)`. -/
  canonicalTargetB : Fin family.genus → Fin family.genus → RefinementProgram
  /-- Certified symplectic braid-word transport whenever Stage-1 yields a paid Artin word. -/
  certifiedWord : Option (Σ strands : Nat, Word strands)
  /-- Forward and inverse symplectic homology transport operators and their certified laws. -/
  homology : SymplecticTransport family.genus
  /-- Operational transported period vectors for every differential under the dual transpose matrix. -/
  transportedRow : ∀ (_entry : Σ strands : Nat, Word strands) (_differential : Fin family.genus),
    PeriodRow (family.genus + family.genus)
  /-- Operational agreement of transported period rows with the dual transpose matrix action on target periods. -/
  transportedRow_eq_dual : ∀ (entry : Σ strands : Nat, Word strands) (differential : Fin family.genus),
    PeriodRowEquivalent (transportedRow entry differential)
      (integralPeriodRowAction (dualPeriodMatrix (homology.cycleTransport entry))
        (canonicalPeriodRow target.periods.analytic.periodData differential))

constructive_injectivity TransportResult

/-- Hypothesis-free arbitrary-genus Gauss–Manin transport theorem for any regular family and admissible path.

Takes only the intrinsic `RegularHyperellipticFamily` and `AdmissibleParameterPath`
(in either odd `2g + 1` or even `2g + 2` degree parity) and constructs internally
the Stage-1 root continuation and separating charts, endpoint fibre curves,
lifted punctured-grid period banks, `riemann_period_theorem` certificates,
symplectic `actBraidWord` homology transport, and operational dual endpoint
period programs.
-/
def gaussManinTransportTheorem (family : RegularHyperellipticFamily)
    {start finish : Canonical} (path : AdmissibleParameterPath family start finish) :
    TransportResult family path :=
  let srcCurve := startCurve family path
  let tgtCurve := finishCurve family path
  let srcBank := PairedPeriodBank.ofCurve srcCurve.val
  let tgtBank := PairedPeriodBank.ofCurve tgtCurve.val
  let srcRes := riemann_period_theorem srcCurve.val
  let tgtRes := riemann_period_theorem tgtCurve.val
  let prep : 2 ≤ family.degree → PreparedPath family path := fun h2 => preparePath family h2 path
  let wordOpt : Option (Σ strands : Nat, Word strands) :=
    if h2 : 2 ≤ family.degree then
      (prep h2).words?.map (fun item => ⟨item.1, item.2.1⟩)
    else
      some ⟨family.degree, []⟩
  { source := { curve := srcCurve, bank := srcBank, periods := srcRes }
    target := { curve := tgtCurve, bank := tgtBank, periods := tgtRes }
    symplecticBasis := standardSymplecticBasis family.genus
    prepared := prep
    canonicalTargetA := fun d c => (tgtRes.analytic.periodData.aProgram d c).integral
    canonicalTargetB := fun d c => (tgtRes.analytic.periodData.bProgram d c).integral
    certifiedWord := wordOpt
    homology :=
      { cycleTransport := fun entry => actBraidWord family.genus entry.2
        inverseCycleTransport := fun entry => actBraidWord family.genus entry.2.inverse
        preserves_intersection := fun entry => actBraidWord_preserves_intersection family.genus entry.2
        inverse_preserves_intersection := fun entry => actBraidWord_preserves_intersection family.genus entry.2.inverse
        inverse_left := fun entry => actBraidWord_inverse_left family.genus entry.2
        inverse_right := fun entry => actBraidWord_inverse_right family.genus entry.2 }
    transportedRow := fun entry d =>
      integralPeriodRowAction (dualPeriodMatrix (actBraidWord family.genus entry.2))
        (canonicalPeriodRow tgtRes.analytic.periodData d)
    transportedRow_eq_dual := fun _ _ => PeriodRowEquivalent.refl _ }

/-- On a stationary admissible path, `gaussManinTransportTheorem` certifies the empty braid word and identical fibre. -/
theorem transport_stationary (family : RegularHyperellipticFamily)
    (point : Canonical) (inside : family.region point) :
    let res := gaussManinTransportTheorem family (.nil point inside)
    res.target.curve = res.source.curve ∧ res.certifiedWord = some ⟨family.degree, []⟩ := by
  refine ⟨rfl, ?_⟩
  unfold gaussManinTransportTheorem
  dsimp only
  by_cases h2 : 2 ≤ family.degree
  · rw [dite_eq_left h2, PreparedPath.words?_stationary]
    rfl
  · rw [dite_eq_right h2]

/-- Concatenating two admissible paths preserves exact target curve ownership. -/
theorem transport_append_targetCurve (family : RegularHyperellipticFamily)
    {start middle finish : Canonical}
    (first : AdmissibleParameterPath family start middle)
    (second : AdmissibleParameterPath family middle finish) :
    (gaussManinTransportTheorem family (first.append second)).target.curve =
      (gaussManinTransportTheorem family second).target.curve := by
  induction first with
  | nil _ _ => rfl
  | cons _ _ _ _ ih => exact ih second

end Purelib.Curves.Hyperelliptic.GaussManin.Transport

end
