module

import Purelib.Curves.Hyperelliptic
import Purelib.Curves.Legendre
import Purelib.Curves.Legendre.Classification
import Purelib.Curves.Legendre.Monodromy.StandardWords
import Purelib.Curves.Legendre.Monodromy.StandardWords.Image
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Matrix.Integral.Two
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Surface.CellularHomology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic

/-! # Regressions for Section 12 Legendre classification and Stage 6 public facades -/

namespace TestPurelib.Curves.Legendre.Classification

open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Legendre.Classification
open Purelib.Curves.Legendre.PicardLefschetz
open Purelib.Curves.Legendre.Monodromy
open Purelib.Curves.Legendre.Monodromy.StandardWords
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Integral
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.CellularHomology.GenusOne

/-- Section 12.1: Normalizing a compound based loop preserves homology matrix, cycle action,
dual periods, idempotence, and signed conjugation closure. -/
example (cycle : GenusOne.Basic.Homology) :
    let loop : BasedLoop :=
      .concat (.zeroLoop .positive) (.concat (.oneLoop .negative) (.reverse (.zeroLoop .positive)))
    let norm := BasedLoop.normalize loop
    let rebuilt := BasedLoop.ofStandardWord norm.standardWord
    StandardWords.matrix norm.standardWord = loop.homologyMatrix ∧
    Homology.actWord (StandardWords.braid norm.standardWord) cycle = loop.cycleTransport cycle ∧
    SignedCongruence loop.homologyMatrix ∧
    rebuilt.homologyMatrix = loop.homologyMatrix ∧
    rebuilt.dualPeriodMatrix = loop.dualPeriodMatrix ∧
    SignedCongruence (Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words.wordMatrix
      (loop.braidWord ++ (BasedLoop.oneLoop .positive).braidWord ++ loop.braidWord.inverse)) :=
  let loop : BasedLoop :=
    .concat (.zeroLoop .positive) (.concat (.oneLoop .negative) (.reverse (.zeroLoop .positive)))
  let norm := BasedLoop.normalize loop
  ⟨norm.matrix_eq, norm.cycleTransport_eq cycle, norm.signed,
    (BasedLoop.normalize_idempotent loop).1,
    (BasedLoop.normalize_idempotent loop).2,
    BasedLoop.conjugate_signedCongruence loop.braidWord (BasedLoop.signedCongruence loop)
      (.oneLoop .positive)⟩

/-- Section 12.2: Signed-image bridge realizes a nontrivial matrix in `SignedCongruence` and excludes `-I`. -/
example (loop : BasedLoop) :
    let sample := Two.matrix₂ 5 2 2 1
    let valid : SignedCongruence sample := by decide +kernel
    (BasedLoop.ofSignedMatrix sample valid).val.homologyMatrix = sample ∧
    loop.homologyMatrix ≠ Two.matrix₂ (-1) 0 0 (-1) :=
  let sample := Two.matrix₂ 5 2 2 1
  let valid : SignedCongruence sample := by decide +kernel
  ⟨(BasedLoop.ofSignedMatrix sample valid).property,
    BasedLoop.negIdentity_not_in_basedLoop_image loop⟩

/-- Section 12.3: Certified 2-segment connectors work from real, upper-half, and lower-half regular points. -/
example (cycle left right : GenusOne.Basic.Homology) :
    let connReal := connectorToBase ⟨-1, 0⟩ (by decide +kernel) (by decide +kernel)
    let connUpper := connectorToBase ⟨3, 5⟩ (by decide +kernel) (by decide +kernel)
    let connLower := connectorToBase ⟨1 / 2, -3⟩ (by decide +kernel) (by decide +kernel)
    connReal.transport.homology.inverseCycleTransport (connReal.transport.homology.cycleTransport cycle) = cycle ∧
    connUpper.transport.homology.inverseCycleTransport (connUpper.transport.homology.cycleTransport cycle) = cycle ∧
    intersection (connLower.transport.homology.cycleTransport left)
      (connLower.transport.homology.cycleTransport right) = intersection left right ∧
    connLower.reversePrepared.word = connLower.prepared.word.inverse :=
  let connReal := connectorToBase ⟨-1, 0⟩ (by decide +kernel) (by decide +kernel)
  let connUpper := connectorToBase ⟨3, 5⟩ (by decide +kernel) (by decide +kernel)
  let connLower := connectorToBase ⟨1 / 2, -3⟩ (by decide +kernel) (by decide +kernel)
  ⟨connReal.transport.homology.inverse_left cycle,
    connUpper.transport.homology.inverse_left cycle,
    connLower.transport.homology.preserves_intersection left right,
    connLower.reverse_word⟩

/-- Stage 6 public facade reachability: all three headline theorems are publicly reachable from
`Purelib.Curves.Hyperelliptic` and `Purelib.Curves.Legendre`. -/
example (nodal : Family.SimpleNodalHyperellipticFamily)
    (regular : Family.RegularHyperellipticFamily)
    (point : Canonical) (inside : regular.region point) :
    (PicardLefschetz.picardLefschetzTheorem nodal).degeneration.smoothingMultiplicity = 1 ∧
    (legendrePicardLefschetzTheorem 0).patch.smoothingWinding = 2 ∧
    (GaussManin.Transport.gaussManinTransportTheorem regular (.nil point inside)).target.curve =
      (GaussManin.Transport.gaussManinTransportTheorem regular (.nil point inside)).source.curve ∧
    ((GaussManin.Connection.gaussManinConnectionTheorem regular).atPoint point inside).fibre.val.polynomial =
      (GaussManin.Transport.gaussManinTransportTheorem regular (.nil point inside)).source.curve.val.polynomial :=
  ⟨(PicardLefschetz.picardLefschetzTheorem nodal).degeneration.smoothingMultiplicity_eq,
    (legendrePicardLefschetzTheorem 0).patch.smoothingWinding_eq,
    (GaussManin.Transport.transport_stationary regular point inside).1,
    GaussManin.Connection.connection_transport_same_fibre regular point inside⟩

/-- Cut-bank double-correction monodromy contract reachable from `Purelib.Curves.Legendre`. -/
example := @Purelib.Curves.Legendre.PicardLefschetz.monodromy_eq_cutBank_doubleCorrection

end TestPurelib.Curves.Legendre.Classification
