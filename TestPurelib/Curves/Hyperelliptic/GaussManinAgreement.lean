module

import Purelib.Data.Rat.AccuracyRequest
import Purelib.Curves.Hyperelliptic.Family
import Purelib.Curves.Hyperelliptic.GaussManin.Connection
import Purelib.Curves.Hyperelliptic.PicardLefschetz
import Purelib.Curves.Legendre.GaussManin.Connection
import Purelib.Curves.Legendre.Paths.SafePath
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Topology.Surface.CellularHomology

open Purelib.Data.Rat (AccuracyRequest)
/-! # Regressions for Stage 5 connection and geometric transport agreement -/

namespace TestPurelib.Curves.Hyperelliptic.GaussManinAgreement

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Agreement
open Purelib.Curves.Hyperelliptic.PicardLefschetz
open Purelib.Curves.Legendre.GaussManin.Agreement
open Purelib.Curves.Legendre.Paths
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian
open Purelib.Topology.Surface.CellularHomology

/-- Stationary Legendre `SafePath` agreement gives target connection, subdivision, and round-trip bounds. -/
example (initial : Vec Canonical 2) (request : AccuracyRequest) :
    let point : Canonical := ⟨1 / 4, 2⟩
    let path : SafePath point point := .nil point
    let pkg := safePathAgreement path (by decide +kernel) (by decide +kernel)
    let ret := pkg.selectReturn (Norm.vector initial) (Norm.vector_nonnegative initial) request
    pkg.targetConnection.connectionMatrix = pkg.sourceConnection.connectionMatrix ∧
    Norm.vector (zipWith (· - ·)
      (pkg.eulerTransport 1 (by decide) initial).value
      (pkg.subdividedTransport 1 (by decide) initial).values.2) ≤
      4 * (pkg.eulerTransport 1 (by decide) initial).refinementScale (Norm.vector initial) 0 /
        ((min 1 1 : Nat) : Rational) ∧
    Norm.vector (zipWith (· - ·) initial
      (path.reverse.prepareConnection ret.refinement ret.refinement_positive
        (pkg.eulerTransport ret.refinement ret.refinement_positive initial).value).value) <
      request.tolerance :=
  let point : Canonical := ⟨1 / 4, 2⟩
  let path : SafePath point point := .nil point
  let pkg := safePathAgreement path (by decide +kernel) (by decide +kernel)
  let ret := pkg.selectReturn (Norm.vector initial) (Norm.vector_nonnegative initial) request
  ⟨pkg.targetConnection.connectionMatrix_eq.trans pkg.sourceConnection.connectionMatrix_eq.symm,
    pkg.subdivision_error_le (by decide) 1 (by decide) initial,
    pkg.roundTrip_lt (Norm.vector_nonnegative initial) request ret.refinement_positive ret.refinement_positive
      le_rfl le_rfl le_rfl⟩

/-- Arbitrary-genus Stage-5 `pathAgreement` on `legendreRegularFamily` requires no endpoint region
hypotheses and certifies shared fibres and empty word. -/
example :
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    let pkg := pathAgreement legendreRegularFamily (.nil ⟨1 / 4, 2⟩ inside)
    pkg.transport.target.curve = pkg.transport.source.curve ∧
    pkg.transport.certifiedWord = some ⟨legendreRegularFamily.degree, []⟩ ∧
    pkg.startConnection.fibre.val.polynomial = pkg.finishConnection.fibre.val.polynomial :=
  pathAgreement_stationary legendreRegularFamily ⟨1 / 4, 2⟩
    ((legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩)

/-- Nodal monodromy agreement holds for any `SimpleNodalHyperellipticFamily` across arbitrary genus,
including inverse intersection preservation, inverse vanishing-cycle fixation, and orthogonal fixation. -/
example (family : SimpleNodalHyperellipticFamily)
    (cycle left right : FirstHomology family.genus) :
    let pl := picardLefschetzTheorem family
    intersection (pl.action.monodromy left) (pl.action.monodromy right) = intersection left right ∧
    intersection (pl.action.inverseMonodromy left) (pl.action.inverseMonodromy right) = intersection left right ∧
    pl.action.inverseMonodromy (pl.action.monodromy cycle) = cycle ∧
    pl.action.monodromy (pl.action.inverseMonodromy cycle) = cycle ∧
    pl.action.monodromy pl.action.vanishingCycle = pl.action.vanishingCycle ∧
    pl.action.inverseMonodromy pl.action.vanishingCycle = pl.action.vanishingCycle ∧
    (intersection cycle pl.action.vanishingCycle = 0 →
      pl.action.monodromy cycle = cycle ∧ pl.action.inverseMonodromy cycle = cycle) :=
  nodalMonodromy_agreement family cycle left right

end TestPurelib.Curves.Hyperelliptic.GaussManinAgreement
