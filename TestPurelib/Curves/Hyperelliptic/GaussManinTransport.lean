module

import Purelib.Curves.Hyperelliptic.Family
import Purelib.Curves.Hyperelliptic.GaussManin.Transport
import Purelib.Curves.Legendre.GaussManin.Transport
import Purelib.Curves.Legendre.Monodromy
import Purelib.Curves.Legendre.PicardLefschetz
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Vector.Dot
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Surface.CellularHomology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic
import Purelib.Topology.Surface.CellularHomology.Transvection
import TestPurelib.Curves.Hyperelliptic.Family

/-! # Regressions for Stage 3 Gauss–Manin period transport (Legendre and arbitrary genus) -/

namespace TestPurelib.Curves.Hyperelliptic.GaussManinTransport

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.GaussManin.Transport
open Purelib.Curves.Legendre.Paths
open Purelib.Curves.Legendre.PicardLefschetz
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.CellularHomology.GenusOne
open TestPurelib.Curves.Hyperelliptic.Family (tiePrepared evenDegFourBivariate evenDegFourFamily)

/-- Polygonal Legendre Gauss–Manin transport satisfies inverse, composition, reversal, transpose, and
intersection laws (both forward and inverse). -/
example (cycle left right : GenusOne.Basic.Homology) (evals coords : Purelib.Data.Vector Int 2) :
    let res := transportPolygonal tiePrepared
    res.homology.inverseCycleTransport (res.homology.cycleTransport cycle) = cycle ∧
    res.homology.cycleTransport (res.homology.inverseCycleTransport cycle) = cycle ∧
    intersection (res.homology.cycleTransport left) (res.homology.cycleTransport right) = intersection left right ∧
    intersection (res.homology.inverseCycleTransport left) (res.homology.inverseCycleTransport right) =
      intersection left right ∧
    (transportPolygonal (tiePrepared.append tiePrepared rfl)).homology.cycleTransport cycle =
      res.homology.cycleTransport (res.homology.cycleTransport cycle) ∧
    (transportPolygonal tiePrepared.reverse).homology.cycleTransport cycle =
      res.homology.inverseCycleTransport cycle ∧
    Purelib.LinearAlgebra.Vector.Dot.dot
        (Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector
          (Dual.periodMatrix res.word) evals) coords =
      Purelib.LinearAlgebra.Vector.Dot.dot evals
        (Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector
          (Words.wordMatrix res.word) coords) :=
  let res := transportPolygonal tiePrepared
  ⟨res.homology.inverse_left cycle, res.homology.inverse_right cycle,
    res.homology.preserves_intersection left right, res.homology.inverse_preserves_intersection left right,
    transportPolygonal_append_homology tiePrepared tiePrepared rfl cycle,
    transportPolygonal_reverse_homology tiePrepared cycle,
    res.dual_period_transpose evals coords⟩

/-- Round-trip operational period transport on the diagonal Legendre polygon recovers the source periods. -/
def tieRoundTripPeriods := transportPolygonal_roundTrip_periods tiePrepared

/-- Standard Legendre loops agree with Stage-2 `legendrePicardLefschetzTheorem 0` and `1`. -/
example {parameter : Canonical} {frame : Frame parameter} (loops : Monodromy.StandardLoops frame)
    (cycle : GenusOne.Basic.Homology) :
    Homology.actWord loops.zeroPath.word cycle = (legendrePicardLefschetzTheorem 0).action.monodromy cycle ∧
    Homology.actWord loops.onePath.word cycle = (legendrePicardLefschetzTheorem 1).action.monodromy cycle :=
  standardLoops_agrees_with_picardLefschetz loops cycle

/-- Odd-degree genus-1 `gaussManinTransportTheorem` on `legendreRegularFamily` at `λ = 1/4 + 2i`. -/
example :
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    let res := gaussManinTransportTheorem legendreRegularFamily (.nil ⟨1 / 4, 2⟩ inside)
    res.target.curve = res.source.curve ∧ res.certifiedWord = some ⟨legendreRegularFamily.degree, []⟩ :=
  transport_stationary legendreRegularFamily ⟨1 / 4, 2⟩
    ((legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩)

/-- Even-degree (`2g + 2 = 4`) `gaussManinTransportTheorem` certifies exact fibre and period banks. -/
example :
    let res := gaussManinTransportTheorem evenDegFourFamily (.nil ⟨1 / 2, 0⟩ rfl)
    res.target.curve = res.source.curve ∧ res.certifiedWord = some ⟨evenDegFourFamily.degree, []⟩ ∧
      res.source.curve.val.polynomial = atInner ⟨1 / 2, 0⟩ evenDegFourBivariate :=
  let res := gaussManinTransportTheorem evenDegFourFamily (.nil ⟨1 / 2, 0⟩ rfl)
  ⟨(transport_stationary evenDegFourFamily ⟨1 / 2, 0⟩ rfl).1,
    (transport_stationary evenDegFourFamily ⟨1 / 2, 0⟩ rfl).2,
    res.source.curve.property⟩

/-- Non-trivial arbitrary-genus (`g = 2`, 5-strand & 6-strand) braid-word symplectic transport and inverse. -/
example (cycle left right : FirstHomology 2) :
    let w5 : Word 5 := [⟨⟨0, by decide⟩, .positive⟩, ⟨⟨2, by decide⟩, .negative⟩, ⟨⟨3, by decide⟩, .positive⟩]
    let w6 : Word 6 := [⟨⟨0, by decide⟩, .positive⟩, ⟨⟨4, by decide⟩, .negative⟩]
    intersection (actBraidWord 2 w5 left) (actBraidWord 2 w5 right) = intersection left right ∧
    actBraidWord 2 w5.inverse (actBraidWord 2 w5 cycle) = cycle ∧
    intersection (actBraidWord 2 w6 left) (actBraidWord 2 w6 right) = intersection left right ∧
    actBraidWord 2 w6.inverse (actBraidWord 2 w6 cycle) = cycle :=
  ⟨actBraidWord_preserves_intersection 2 _ left right,
    actBraidWord_inverse_left 2 _ cycle,
    actBraidWord_preserves_intersection 2 _ left right,
    actBraidWord_inverse_left 2 _ cycle⟩

end TestPurelib.Curves.Hyperelliptic.GaussManinTransport
