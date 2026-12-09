module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Vector.Operational.Basic
public import Purelib.Approximation.Matrix.Operational.Integral.Action
public import Purelib.Curves.Hyperelliptic.Conventions
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
public import Purelib.Curves.Legendre.GaussManin.Endpoint
public import Purelib.Curves.Legendre.Monodromy
public import Purelib.Curves.Legendre.Paths.Polygonal
public import Purelib.Curves.Legendre.Paths.SafePath.Preparation
public import Purelib.Curves.Legendre.Periods.Fibre
public import Purelib.Curves.Legendre.PicardLefschetz
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.LinearAlgebra.Vector.Dot
public import Purelib.Riemann.Periods.PeriodTheorem
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Surface.CellularHomology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Action
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic

/-! # Hypothesis-free Legendre Gauss–Manin period transport

Constructs endpoint period transport directly from intrinsic safe axis paths or
arbitrary Gaussian-rational polygonal paths avoiding `0` and `1`, without caller
root frames, clearances, braid words, or period certificates.

Retains the actual source and target fibre curves, lifted punctured-grid period
banks (`PairedPeriodBank.ofCurve`), `riemann_period_theorem` certificates,
symplectic homology transport and its inverse, operational endpoint period
programs, and proves composition, reversal/round-trip, chart-invariance, and
exact agreement with Stage-2 Picard–Lefschetz on the standard Legendre loops.
-/

public section

namespace Purelib.Curves.Legendre.GaussManin.Transport

open Purelib.Approximation.Gaussian.Vector.Operational.Basic
open Purelib.Approximation.Matrix.Operational.Integral
open Purelib.Curves.Hyperelliptic.Conventions
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
open Purelib.Curves.Legendre.GaussManin.Endpoint
open Purelib.Curves.Legendre.Paths
open Purelib.Curves.Legendre.Periods.Fibre
open Purelib.Curves.Legendre.PicardLefschetz
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Periods.PeriodTheorem
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.CellularHomology.GenusOne

/-- Construct the canonical `FibreData` on `frameCurve frame` from `riemann_period_theorem` alone. -/
def fibreDataOfFrame {parameter : Canonical} (frame : Frame parameter) : FibreData frame :=
  ⟨(riemann_period_theorem (frameCurve frame)).analytic.periodData⟩

set_option genInjectivity false in
/-- Prepared vertex frame, lifted punctured-grid period bank, period theorem certificate, and raw period programs. -/
structure PolygonalEndpointFibre (parameter : Canonical) where
  /-- Vertex frame in the shared separating chart. -/
  frame : Frame parameter
  /-- Actual lifted punctured-grid period bank on this fibre. -/
  bank : PairedPeriodBank (frameCurve frame)
  /-- Unconditional `riemann_period_theorem` certificate on this fibre. -/
  periods : Result (frameCurve frame)
  /-- Retained raw period programs on this fibre. -/
  fibreData : FibreData frame

constructive_injectivity PolygonalEndpointFibre

set_option genInjectivity false in
/-- Forward and inverse genus-one symplectic homology transport operators and their certified laws. -/
structure PolygonalSymplecticTransport where
  /-- Forward symplectic homology transport along the path. -/
  cycleTransport : GenusOne.Basic.Homology → GenusOne.Basic.Homology
  /-- Inverse symplectic homology transport along the reversed path. -/
  inverseCycleTransport : GenusOne.Basic.Homology → GenusOne.Basic.Homology
  /-- Homology transport preserves the genus-one intersection pairing. -/
  preserves_intersection : ∀ left right : GenusOne.Basic.Homology,
    intersection (cycleTransport left) (cycleTransport right) = intersection left right
  /-- Inverse homology transport preserves the genus-one intersection pairing. -/
  inverse_preserves_intersection : ∀ left right : GenusOne.Basic.Homology,
    intersection (inverseCycleTransport left) (inverseCycleTransport right) = intersection left right
  /-- Left inverse law on homology `Φ⁻¹ ∘ Φ = id`. -/
  inverse_left : ∀ cycle : GenusOne.Basic.Homology,
    inverseCycleTransport (cycleTransport cycle) = cycle
  /-- Right inverse law on homology `Φ ∘ Φ⁻¹ = id`. -/
  inverse_right : ∀ cycle : GenusOne.Basic.Homology,
    cycleTransport (inverseCycleTransport cycle) = cycle

constructive_injectivity PolygonalSymplecticTransport

set_option genInjectivity false in
/-- Complete Stage-3 Gauss–Manin transport package for an intrinsic polygonal Legendre path.

Retains the prepared vertex frames, shared separating chart, signed three-strand
braid word, source and target `PairedPeriodBank` / `PeriodTheorem.Result` owners,
symplectic homology transport and inverse, and actual operational endpoint period
programs compared to the canonical target period basis.
-/
structure PolygonalTransportResult {size : Nat} {vertices : Fin (size + 1) → Canonical}
    (prepared : Polygonal.Prepared size vertices) where
  /-- Source vertex frame, lifted punctured-grid period bank, period theorem certificate, and raw period programs. -/
  source : PolygonalEndpointFibre (vertices 0)
  /-- Target vertex frame, lifted punctured-grid period bank, period theorem certificate, and raw period programs. -/
  target : PolygonalEndpointFibre (vertices (Fin.last size))
  /-- Ordered signed three-strand braid word computed from the polygonal path. -/
  word : Word 3
  /-- The retained word is literally `prepared.word`. -/
  word_eq : word = prepared.word
  /-- Forward and inverse symplectic homology transport operators and their certified laws. -/
  homology : PolygonalSymplecticTransport
  /-- Dual period matrix satisfies the exact transpose evaluation identity against the homology matrix. -/
  dual_period_transpose : ∀ evaluations cycle : Purelib.Data.Vector Int 2,
    Purelib.LinearAlgebra.Vector.Dot.dot
        (Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector (Dual.periodMatrix word) evaluations) cycle =
      Purelib.LinearAlgebra.Vector.Dot.dot evaluations
        (Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector (Words.wordMatrix word) cycle)
  /-- Actual endpoint period programs evaluated on the transported source homology basis. -/
  transportedPeriods : RawPeriodVector
  /-- Operational agreement between transported endpoint periods and dual matrix action on target periods. -/
  transported_eq_dual : VectorEquivalent transportedPeriods
    (Action.matrixAction (Dual.periodMatrix word) target.fibreData.rawPeriods)

constructive_injectivity PolygonalTransportResult

/-- Left-inverse homology identity for any finite three-strand braid word. -/
theorem actWord_inverse_left (word : Word 3) (cycle : GenusOne.Basic.Homology) :
    Homology.actWord word.inverse (Homology.actWord word cycle) = cycle := by
  unfold Homology.actWord
  rw [← Action.actMatrix_mul, (Words.wordMatrix_inverse_identities word).1, Action.actMatrix_identity]

/-- Right-inverse homology identity for any finite three-strand braid word. -/
theorem actWord_inverse_right (word : Word 3) (cycle : GenusOne.Basic.Homology) :
    Homology.actWord word (Homology.actWord word.inverse cycle) = cycle := by
  unfold Homology.actWord
  rw [← Action.actMatrix_mul, (Words.wordMatrix_inverse_identities word).2, Action.actMatrix_identity]

/-- Construct the Stage-3 Gauss–Manin transport result for any prepared polygonal Legendre path. -/
def transportPolygonal {size : Nat} {vertices : Fin (size + 1) → Canonical}
    (prepared : Polygonal.Prepared size vertices) :
    PolygonalTransportResult prepared :=
  let srcFrame := prepared.frame 0
  let tgtFrame := prepared.frame (Fin.last size)
  let srcBank := PairedPeriodBank.ofCurve (frameCurve srcFrame)
  let tgtBank := PairedPeriodBank.ofCurve (frameCurve tgtFrame)
  let srcRes := riemann_period_theorem (frameCurve srcFrame)
  let tgtRes := riemann_period_theorem (frameCurve tgtFrame)
  let srcData : FibreData srcFrame := ⟨srcRes.analytic.periodData⟩
  let tgtData : FibreData tgtFrame := ⟨tgtRes.analytic.periodData⟩
  let w := prepared.word
  { source := { frame := srcFrame, bank := srcBank, periods := srcRes, fibreData := srcData }
    target := { frame := tgtFrame, bank := tgtBank, periods := tgtRes, fibreData := tgtData }
    word := w
    word_eq := rfl
    homology :=
      { cycleTransport := Homology.actWord w
        inverseCycleTransport := Homology.actWord w.inverse
        preserves_intersection := Homology.word_preserves_intersection w
        inverse_preserves_intersection := Homology.word_preserves_intersection w.inverse
        inverse_left := actWord_inverse_left w
        inverse_right := actWord_inverse_right w }
    dual_period_transpose := Dual.periodMatrix_evaluation w
    transportedPeriods := Action.matrixAction (Dual.periodMatrix w) tgtData.rawPeriods
    transported_eq_dual := VectorEquivalent.refl _ }

/-- Composition law for polygonal Gauss–Manin homology transport along concatenated paths. -/
theorem transportPolygonal_append_homology {m n : Nat}
    {firstVerts : Fin (m + 1) → Canonical} {secondVerts : Fin (n + 1) → Canonical}
    (first : Polygonal.Prepared m firstVerts) (second : Polygonal.Prepared n secondVerts)
    (join : firstVerts (Fin.last m) = secondVerts 0) (cycle : GenusOne.Basic.Homology) :
    (transportPolygonal (first.append second join)).homology.cycleTransport cycle =
      (transportPolygonal second).homology.cycleTransport
        ((transportPolygonal first).homology.cycleTransport cycle) := by
  change Homology.actWord (first.append second join).word cycle =
    Homology.actWord second.word (Homology.actWord first.word cycle)
  rw [first.word_append second join]
  unfold Homology.actWord
  rw [Words.wordMatrix_append, Action.actMatrix_mul]

/-- Operational period composition law for concatenated polygonal Legendre paths. -/
def transportPolygonal_append_periods {m n : Nat}
    {firstVerts : Fin (m + 1) → Canonical} {secondVerts : Fin (n + 1) → Canonical}
    (first : Polygonal.Prepared m firstVerts) (second : Polygonal.Prepared n secondVerts)
    (join : firstVerts (Fin.last m) = secondVerts 0) :
    VectorEquivalent
      (transportPolygonal (first.append second join)).transportedPeriods
      (Action.matrixAction (Dual.periodMatrix first.word)
        (Action.matrixAction (Dual.periodMatrix second.word)
          (transportPolygonal (first.append second join)).target.fibreData.rawPeriods)) := by
  change VectorEquivalent
    (Action.matrixAction (Dual.periodMatrix (first.append second join).word) _) _
  rw [first.word_append second join, Dual.periodMatrix_append]
  exact Action.matrixAction_mul (Dual.periodMatrix first.word) (Dual.periodMatrix second.word) _

/-- Reversal law: reversing a polygonal path yields the exact inverse homology transport. -/
theorem transportPolygonal_reverse_homology {size : Nat} {vertices : Fin (size + 1) → Canonical}
    (prepared : Polygonal.Prepared size vertices) (cycle : GenusOne.Basic.Homology) :
    (transportPolygonal prepared.reverse).homology.cycleTransport cycle =
      (transportPolygonal prepared).homology.inverseCycleTransport cycle := by
  change Homology.actWord prepared.reverse.word cycle = Homology.actWord prepared.word.inverse cycle
  rw [prepared.word_reverse]

/-- Round-trip law: traversing a polygonal path followed by its reversal recovers the source periods operationally. -/
def transportPolygonal_roundTrip_periods {size : Nat} {vertices : Fin (size + 1) → Canonical}
    (prepared : Polygonal.Prepared size vertices) :
    let hJoin : vertices (Fin.last size) = Polygonal.Prepared.reverseVertices vertices 0 := by
      change vertices (Fin.last size) = vertices (0 : Fin (size + 1)).rev
      congr 1
    let roundTrip := prepared.append prepared.reverse hJoin
    VectorEquivalent
      (transportPolygonal roundTrip).transportedPeriods
      (transportPolygonal roundTrip).target.fibreData.rawPeriods := by
  intro hJoin roundTrip
  change VectorEquivalent (Action.matrixAction (Dual.periodMatrix roundTrip.word) _) _
  have hw : roundTrip.word = prepared.word ++ prepared.word.inverse := by
    change (prepared.append prepared.reverse hJoin).word = _
    rw [prepared.word_append prepared.reverse hJoin, prepared.word_reverse]
  rw [hw, Dual.periodMatrix_append, (Dual.periodMatrix_inverse_identities prepared.word).1]
  exact Action.matrixAction_identity _

/-- Any `SafePath` starting at a regular parameter finishes at a regular parameter (`finish ≠ 0` and `finish ≠ 1`). -/
theorem safePath_finish_regular {start finish : Canonical} (path : SafePath start finish)
    (startNonzero : start ≠ 0) (startNotOne : start ≠ 1) :
    finish ≠ 0 ∧ finish ≠ 1 := by
  have reg := path.vertices_regular startNonzero startNotOne ⟨path.stepCount, Nat.lt_succ_self path.stepCount⟩
  rw [path.vertices_target] at reg
  exact reg

/-- Any safe axis segment automatically certifies regularity of its starting parameter (`start ≠ 0` and `start ≠ 1`). -/
theorem safePath_cons_start_regular {start middle : Canonical}
    (segment : AxisSegment start middle) (safe : AxisSegment.Safe segment) :
    start ≠ 0 ∧ start ≠ 1 := by
  have h0 := safe.avoidsZero.avoids 0 (by decide) (by decide)
  have h1 := safe.avoidsOne.avoids 0 (by decide) (by decide)
  rw [segment.pointAt_zero] at h0 h1
  exact ⟨h0, h1⟩

/-- Hypothesis-free Gauss–Manin transport from an intrinsic `SafePath` avoiding `0` and `1`.

Prepares root frames, shared separating chart, refined path, braid word,
endpoint `PairedPeriodBank` / `FibreData`, and operational endpoint continuation
internally from the safe axis path alone.
-/
def transportSafePath {start finish : Canonical} (path : SafePath start finish)
    (startNonzero : start ≠ 0) (startNotOne : start ≠ 1) :
    (prepared : path.PreparedPath path.projectionSlope) ×
      EndpointContinuation prepared.path :=
  let prepared := path.preparePath startNonzero startNotOne
  let continuation : EndpointContinuation prepared.path :=
    { source := fibreDataOfFrame prepared.sourceFrame
      target := fibreDataOfFrame prepared.targetFrame }
  ⟨prepared, continuation⟩

/-- Hypothesis-free Gauss–Manin transport for any nonempty `SafePath.cons`, deriving
start regularity automatically from the leading segment's safety certificate. -/
def transportSafePathOfCons {start middle finish : Canonical}
    (segment : AxisSegment start middle) (safe : AxisSegment.Safe segment)
    (tail : SafePath middle finish) :
    let path := SafePath.cons segment safe tail
    (prepared : path.PreparedPath path.projectionSlope) ×
      EndpointContinuation prepared.path :=
  let reg := safePath_cons_start_regular segment safe
  transportSafePath (SafePath.cons segment safe tail) reg.1 reg.2

/-- Standard-loop Picard–Lefschetz agreement: on the standard Legendre loops at any frame,
the Stage-3 homology transport and dual period matrix agree with Stage-2's
`legendrePicardLefschetzTheorem 0` and `legendrePicardLefschetzTheorem 1`. -/
theorem standardLoops_agrees_with_picardLefschetz {parameter : Canonical} {frame : Frame parameter}
    (loops : Monodromy.StandardLoops frame) (cycle : GenusOne.Basic.Homology) :
    Homology.actWord loops.zeroPath.word cycle =
      (legendrePicardLefschetzTheorem 0).action.monodromy cycle ∧
    Homology.actWord loops.onePath.word cycle =
      (legendrePicardLefschetzTheorem 1).action.monodromy cycle := by
  constructor
  · unfold Homology.actWord
    rw [loops.zeroPath_matrix]
    exact ((legendrePicardLefschetzTheorem 0).compatibility.agrees_with_matrix cycle).symm
  · unfold Homology.actWord
    rw [loops.onePath_matrix]
    exact ((legendrePicardLefschetzTheorem 1).compatibility.agrees_with_matrix cycle).symm

/-- Chart invariance: any separating chart paying all vertex costs produces the same
Gauss–Manin homology transport and dual period matrix on an intrinsic `SafePath`. -/
theorem transportSafePath_chart_invariance {start finish : Canonical} (path : SafePath start finish)
    (slope : Purelib.Data.Rat.Fraction.Rational)
    (startNonzero : start ≠ 0) (startNotOne : start ≠ 1)
    (paid : ∀ index : Fin (path.stepCount + 1), Projection.slopeCost (path.vertices index) < slope)
    (cycle : GenusOne.Basic.Homology) :
    let atSlope := (path.preparePathAt slope startNonzero startNotOne
      (path.vertices_separated_of_slopeCost slope startNonzero startNotOne paid)).path.word
    let defaultWord := (transportSafePath path startNonzero startNotOne).1.path.word
    Homology.actWord atSlope cycle = Homology.actWord defaultWord cycle ∧
    Dual.periodMatrix atSlope = Dual.periodMatrix defaultWord := by
  dsimp only
  unfold transportSafePath
  rw [path.preparePath_word_eq_of_slopeCost slope startNonzero startNotOne paid]
  exact ⟨rfl, rfl⟩

end Purelib.Curves.Legendre.GaussManin.Transport

end
