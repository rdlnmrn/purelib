module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.GaussManin.Connection
public import Purelib.Curves.Hyperelliptic.GaussManin.Transport
public import Purelib.Curves.Hyperelliptic.PicardLefschetz
public import Purelib.Data.Gaussian.Basic
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Surface.CellularHomology
public import Purelib.Topology.Surface.CellularHomology.Transvection

/-! # Stage 5: Arbitrary-genus Gauss–Manin connection, transport, and Picard–Lefschetz agreement

Unifies the three headline hyperelliptic theorems across arbitrary genus and
both degree parities (`2g + 1` and `2g + 2`):
- Stage-3 geometric period transport (`gaussManinTransportTheorem`),
- Stage-4 algebraic Gauss–Manin connection (`gaussManinConnectionTheorem`), and
- Stage-2 local nodal Picard–Lefschetz monodromy (`picardLefschetzTheorem`).
-/

public section

namespace Purelib.Curves.Hyperelliptic.GaussManin.Agreement

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Connection
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Hyperelliptic.PicardLefschetz
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Surface.CellularHomology

set_option genInjectivity false in
/-- Unified Stage-5 agreement package linking Stage-3 geometric period transport and Stage-4
Gauss–Manin connection data along an admissible parameter path in any regular hyperelliptic family.

Works uniformly for arbitrary genus `g` and both odd (`2g + 1`) and even (`2g + 2`)
degree parities, certifying shared endpoint curve ownership, exact primitives and
row uniqueness at both endpoints, symplectic homology transport and inverse, and
dual operational period transport.
-/
structure PathAgreement (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) where
  /-- Stage-3 geometric period transport along `path`. -/
  transport : TransportResult family path
  /-- Stage-4 global Gauss–Manin connection across `family`. -/
  connection : ConnectionResult family
  /-- Stage-4 connection package at the start endpoint (derived solely from `path`). -/
  startConnection : FibreConnection family start path.startLeading_nonzero path.startResultant_nonzero
  /-- Stage-4 connection package at the finish endpoint (derived solely from `path`). -/
  finishConnection : FibreConnection family finish path.finishLeading_nonzero path.finishResultant_nonzero
  /-- Start connection and start transport fibres carry the exact same specialized polynomial. -/
  start_fibre_eq : startConnection.fibre.val.polynomial = transport.sourceCurve.val.polynomial
  /-- Finish connection and target transport fibres carry the exact same specialized polynomial. -/
  finish_fibre_eq : finishConnection.fibre.val.polynomial = transport.targetCurve.val.polynomial
  /-- Forward symplectic homology transport preserves the genus-`g` intersection pairing. -/
  preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology family.genus),
    intersection (transport.cycleTransport entry left) (transport.cycleTransport entry right) =
      intersection left right
  /-- Inverse symplectic homology transport preserves the genus-`g` intersection pairing. -/
  inverse_preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology family.genus),
    intersection (transport.inverseCycleTransport entry left) (transport.inverseCycleTransport entry right) =
      intersection left right
  /-- Left inverse law on homology `Φ⁻¹ ∘ Φ = id`. -/
  inverse_left : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology family.genus),
    transport.inverseCycleTransport entry (transport.cycleTransport entry cycle) = cycle
  /-- Right inverse law on homology `Φ ∘ Φ⁻¹ = id`. -/
  inverse_right : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology family.genus),
    transport.cycleTransport entry (transport.inverseCycleTransport entry cycle) = cycle

constructive_injectivity PathAgreement

/-- Construct the unified Stage-5 `PathAgreement` internally from any regular family and admissible path,
requiring no separate endpoint `family.region` hypotheses. -/
def pathAgreement (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    PathAgreement family path :=
  let tr := gaussManinTransportTheorem family path
  let conn := gaussManinConnectionTheorem family
  let startConn := FibreConnection.ofPathStart family path
  let finishConn := FibreConnection.ofPathFinish family path
  { transport := tr
    connection := conn
    startConnection := startConn
    finishConnection := finishConn
    start_fibre_eq := startConn.fibre.property.trans tr.sourceCurve.property.symm
    finish_fibre_eq := finishConn.fibre.property.trans tr.targetCurve.property.symm
    preserves_intersection := tr.preserves_intersection
    inverse_preserves_intersection := tr.inverse_preserves_intersection
    inverse_left := tr.inverse_left
    inverse_right := tr.inverse_right }

/-- On a stationary admissible path, `pathAgreement` certifies identical source/target curves,
identical start/finish connection polynomials, and the empty-word identity transport. -/
theorem pathAgreement_stationary (family : RegularHyperellipticFamily)
    (point : Canonical) (inside : family.region point) :
    let pkg := pathAgreement family (.nil point inside)
    pkg.transport.targetCurve = pkg.transport.sourceCurve ∧
    pkg.transport.certifiedWord = some ⟨family.degree, []⟩ ∧
    pkg.startConnection.fibre.val.polynomial = pkg.finishConnection.fibre.val.polynomial :=
  let pkg := pathAgreement family (.nil point inside)
  let st := transport_stationary family point inside
  ⟨st.1, st.2, pkg.startConnection.fibre.property.trans pkg.finishConnection.fibre.property.symm⟩

/-- Stage-5 nodal monodromy agreement: for any simple nodal hyperelliptic family (arbitrary genus,
both parities), `picardLefschetzTheorem` certifies forward and inverse symplectic invariance,
positive/negative inversion, vanishing-cycle invariance, and orthogonal-cycle fixation on `H₁(Σ_g; ℤ)`. -/
theorem nodalMonodromy_agreement (family : SimpleNodalHyperellipticFamily)
    (cycle left right : FirstHomology family.genus) :
    let pl := picardLefschetzTheorem family
    intersection (pl.monodromy left) (pl.monodromy right) = intersection left right ∧
    intersection (pl.inverseMonodromy left) (pl.inverseMonodromy right) = intersection left right ∧
    pl.inverseMonodromy (pl.monodromy cycle) = cycle ∧
    pl.monodromy (pl.inverseMonodromy cycle) = cycle ∧
    pl.monodromy pl.vanishingCycle = pl.vanishingCycle ∧
    pl.inverseMonodromy pl.vanishingCycle = pl.vanishingCycle ∧
    (intersection cycle pl.vanishingCycle = 0 →
      pl.monodromy cycle = cycle ∧ pl.inverseMonodromy cycle = cycle) :=
  let pl := picardLefschetzTheorem family
  ⟨pl.preserves_intersection left right,
    pl.inverse_preserves_intersection left right,
    pl.inverse_left cycle,
    pl.inverse_right cycle,
    pl.fixes_vanishingCycle,
    pl.inverse_fixes_vanishingCycle,
    fun orth => ⟨pl.fixes_complementary cycle orth, pl.inverse_fixes_complementary cycle orth⟩⟩

end Purelib.Curves.Hyperelliptic.GaussManin.Agreement

end
