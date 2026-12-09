module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.PathMesh
meta import Purelib.Elab.ConstructiveInjectivity

/-! Generated Sturm meshes and signed inventories on checked Hermitian paths. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path

/-- Concatenating two meshes preserves the final cell of the right mesh. -/
theorem CellMesh.append_last {n : Nat} {piece : RawPiece n} {l m u : Rational}
    (first : CellMesh piece l m) (rest : CellMesh piece m u) :
    (first.append rest).last = rest.last := by
  induction first with
  | single _ => rfl
  | cons _ _ ih => exact ih rest

namespace SturmMesh

open Purelib.Data.Rat
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.SpectralFlow.Crossings

variable {n : Nat}

set_option genInjectivity false in
/-- A certified isolated segment for each original piece, joined at the path's checked endpoints. -/
inductive Segments : {pieces : List (RawPiece n)} → Chain pieces → Type where
  /-- The certified segment of the final piece. -/
  | single {p : RawPiece n} {ord : p.start < p.stop} {h : CoefficientHermitian p}
      (seg : IsolatedSegment p h p.start p.stop ord.le) : Segments (.single ord h)
  /-- The head segment and all regular pieces after its clear join. -/
  | cons {p q : RawPiece n} {tail : List (RawPiece n)} {ord : p.start < p.stop}
      {h : CoefficientHermitian p} {rest : Chain (q :: tail)} {bounds entries}
      (seg : IsolatedSegment p h p.start p.stop ord.le) (next : Segments rest) :
      Segments (.cons ord h bounds entries rest)

constructive_injectivity Segments

set_option genInjectivity false in
/-- The certified full-piece segment located at one original piece of a checked path. -/
structure LocatedSegment (piece : RawPiece n) where
  /-- The retained Hermitian certificate of the piece. -/
  hermitian : CoefficientHermitian piece
  /-- The piece endpoints are ordered. -/
  ordered : piece.start ≤ piece.stop
  /-- The certified isolated segment covering the full piece. -/
  segment : IsolatedSegment piece hermitian piece.start piece.stop ordered

constructive_injectivity LocatedSegment

/-- Read the certified full-piece segment at a retained path location. -/
def Segments.atLocation {pieces : List (RawPiece n)} {chain : Chain pieces} :
    Segments chain → {value : Rational} → (location : Location pieces value) →
    LocatedSegment (pieces.get location.index)
  | .single (ord := ord) (h := h) seg, _, .here _ _ => ⟨h, ord.le, seg⟩
  | .cons (ord := ord) (h := h) seg _, _, .here _ _ => ⟨h, ord.le, seg⟩
  | .cons _ next, _, .later location => next.atLocation location

/-- Read the original piece meshes from the very same crossing and clearance cells. -/
def Segments.meshes {pieces : List (RawPiece n)} {chain : Chain pieces} :
    Segments chain → PieceMeshes pieces
  | .single seg => .cons (meshOfIsolatedSegment seg le_rfl le_rfl) .nil
  | .cons seg next => .cons (meshOfIsolatedSegment seg le_rfl le_rfl) next.meshes

/-- The mesh at any retained path location is the mesh of the segment at that exact location. -/
theorem Segments.meshes_atLocation {pieces : List (RawPiece n)} {chain : Chain pieces}
    (segs : Segments chain) {value : Rational} (location : Location pieces value) :
    segs.meshes.atLocation location =
      meshOfIsolatedSegment (segs.atLocation location).segment le_rfl le_rfl := by
  induction segs with
  | single _ =>
    cases location with
    | here _ _ => rfl
    | later loc => cases loc
  | cons _ _ ih =>
    cases location with
    | here _ _ => rfl
    | later loc => exact ih loc

/-- Every singular rational parameter on a checked path lies in an isolated crossing event of its located segment. -/
theorem Segments.completeness {pieces : List (RawPiece n)} {chain : Chain pieces}
    (segs : Segments chain) {value : Rational} (location : Location pieces value)
    (detZero : scalarDeterminant n ((pieces.get location.index).eval value) = 0) :
    ∃ ev ∈ (segs.atLocation location).segment.events,
      ev.lower ≤ value ∧ value ≤ ev.upper ∧ ev.factor.eval ⟨value, 0⟩ = 0 := by
  induction segs with
  | single seg =>
    cases location with
    | here lo hi => exact seg.completeness value ⟨lo, hi⟩ detZero
    | later loc => cases loc
  | cons seg _ ih =>
    cases location with
    | here lo hi => exact seg.completeness value ⟨lo, hi⟩ detZero
    | later loc => exact ih loc detZero

/-- Collect the per-piece signed crossings into the checked path inventory. -/
def Segments.inventory {p : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (p :: tail)} :
    Segments chain → IsolatedPathInventory chain
  | .single seg => .single le_rfl _ seg
  | .cons seg next => .clearJoin le_rfl _ seg next.inventory

/-- The signed crossings of any certified path segmentation telescope to the whole-path inertia drop. -/
theorem Segments.inventory_signedFlow {p : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (p :: tail)}
    (segs : Segments chain) :
    segs.inventory.signedFlow =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int) :=
  segs.inventory.signedFlow_eq_inertia_diff

/-- Compute all mesh segments of a checked chain with per-piece isolated regularity witnesses,
requiring nonsingularity only at the initial endpoint and each piece's upper endpoint (joins are
transported across checked chain continuity). -/
def preparePath {p : RawPiece n} {tail : List (RawPiece n)} (chain : Chain (p :: tail))
    (regularity : ∀ q ∈ p :: tail, (h : CoefficientHermitian q) → Σ budget, IsolatedPieceWitness budget q h)
    (startClear : scalarDeterminant n (p.eval p.start) ≠ 0)
    (stopsClear : ∀ q ∈ p :: tail, scalarDeterminant n (q.eval q.stop) ≠ 0) : Segments chain :=
  match chain with
  | .single ord h =>
    let ⟨_, w⟩ := regularity p (List.Mem.head _) h
    .single (segment w ord startClear (stopsClear p (List.Mem.head _)))
  | .cons (next := q) ord h _ entries rest =>
    let ⟨_, w⟩ := regularity p (List.Mem.head _) h
    have stopClear : scalarDeterminant n (p.eval p.stop) ≠ 0 := stopsClear p (List.Mem.head _)
    have nextStartClear : scalarDeterminant n (q.eval q.start) ≠ 0 := by
      have eqMat := Purelib.LinearAlgebra.Matrix.matrix_ext entries
      rw [← eqMat]
      exact stopClear
    .cons (segment w ord startClear stopClear)
      (preparePath rest (fun r mem => regularity r (List.Mem.tail _ mem)) nextStartClear
        (fun r mem => stopsClear r (List.Mem.tail _ mem)))

/-- The signed crossings of the generated mesh telescope to the inertia drop on the whole path. -/
theorem preparePath_signedFlow {p : RawPiece n} {tail : List (RawPiece n)} (chain : Chain (p :: tail))
    (regularity : ∀ q ∈ p :: tail, (h : CoefficientHermitian q) → Σ budget, IsolatedPieceWitness budget q h)
    (startClear : scalarDeterminant n (p.eval p.start) ≠ 0)
    (stopsClear : ∀ q ∈ p :: tail, scalarDeterminant n (q.eval q.stop) ≠ 0) :
    (preparePath chain regularity startClear stopsClear).inventory.signedFlow =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int) :=
  (preparePath chain regularity startClear stopsClear).inventory_signedFlow

/-- Compute Sturm mesh segments along a checked chain from a uniform gap lower bound across all pieces. -/
def preparePathOfUniformGap {p : RawPiece n} {tail : List (RawPiece n)} (chain : Chain (p :: tail))
    (gap : Rational) (positive : 0 < gap)
    (uniform : ∀ q ∈ p :: tail, (h : CoefficientHermitian q) →
      ∀ t : Rational, q.start ≤ t ∧ t ≤ q.stop →
        ∃ clear : Diagonalization.EndpointClear (q.prepareAt h t).diagonalization,
          gap ≤ clear.inverse.inertiaRadiusSq) : Segments chain :=
  match chain with
  | .single ord h =>
    have u := uniform p (List.Mem.head _) h
    have regular (t : Rational) (inside : p.start ≤ t ∧ t ≤ p.stop) : scalarDeterminant n (p.eval t) ≠ 0 := by
      obtain ⟨clear, _⟩ := u t inside
      exact determinant_ne_zero_of_endpointClear t clear
    .single (segment (IsolatedPieceWitness.ofUniformClearance 0 p h ord.le gap positive u) ord
      (regular p.start ⟨le_rfl, ord.le⟩) (regular p.stop ⟨ord.le, le_rfl⟩))
  | .cons ord h _ _ rest =>
    have u := uniform p (List.Mem.head _) h
    have regular (t : Rational) (inside : p.start ≤ t ∧ t ≤ p.stop) : scalarDeterminant n (p.eval t) ≠ 0 := by
      obtain ⟨clear, _⟩ := u t inside
      exact determinant_ne_zero_of_endpointClear t clear
    .cons (segment (IsolatedPieceWitness.ofUniformClearance 0 p h ord.le gap positive u) ord
      (regular p.start ⟨le_rfl, ord.le⟩) (regular p.stop ⟨ord.le, le_rfl⟩))
      (preparePathOfUniformGap rest gap positive fun r mem => uniform r (List.Mem.tail _ mem))

/-- A uniformly gapped checked chain has zero total signed spectral flow. -/
theorem preparePathOfUniformGap_signedFlow_zero :
    {p : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (p :: tail)) → (gap : Rational) → (positive : 0 < gap) →
    (uniform : ∀ q ∈ p :: tail, (h : CoefficientHermitian q) →
      ∀ t : Rational, q.start ≤ t ∧ t ≤ q.stop →
        ∃ clear : Diagonalization.EndpointClear (q.prepareAt h t).diagonalization,
          gap ≤ clear.inverse.inertiaRadiusSq) →
    (preparePathOfUniformGap chain gap positive uniform).inventory.signedFlow = 0
  | p, [], .single ord h, gap, positive, uniform =>
    segment_ofUniformGap_signedFlow_zero p h ord gap positive (uniform p (List.Mem.head _) h) _ _
  | p, _ :: _, .cons ord h _ _ rest, gap, positive, uniform => by
    change (segment _ ord _ _).signedFlow +
      (preparePathOfUniformGap rest gap positive
        (fun r mem => uniform r (List.Mem.tail _ mem))).inventory.signedFlow = 0
    rw [segment_ofUniformGap_signedFlow_zero p h ord gap positive (uniform p (List.Mem.head _) h) _ _,
      preparePathOfUniformGap_signedFlow_zero rest gap positive (fun r mem => uniform r (List.Mem.tail _ mem))]
    rfl

/-- Construct a certified `IsolatedPathInventoryFrom` from any `IsolatedPathWitnessFrom` (supporting
both clear joins and singular transverse joins), using central-third Sturm subdivision on every
interior subinterval. -/
@[expose] def prepareInventoryFrom {clearanceBudget : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    (w : IsolatedPathWitnessFrom clearanceBudget chain) →
    (startPoint : Rational) → (startGe : piece.start ≤ startPoint) → (startLt : startPoint < piece.stop) →
    (startDetNe : scalarDeterminant n (piece.eval startPoint) ≠ 0) →
    (endDetNe : scalarDeterminant n (chain.lastPiece.eval chain.lastPiece.stop) ≠ 0) →
    IsolatedPathInventoryFrom chain startPoint startGe startLt
  | p, [], .single _ _, .single pw, startPoint, startGe, startLt, startDetNe, endDetNe =>
    .single startGe startLt
      (segmentOn pw ⟨⟨startPoint, p.stop, startLt.le⟩, startLt⟩ startGe le_rfl startDetNe endDetNe)
  | p, nxt :: _, .cons _ _ _ entries rest, .clearJoin pw jClear _ tw,
      startPoint, startGe, startLt, startDetNe, endDetNe =>
    have joinDetNeP : scalarDeterminant n (p.eval p.stop) ≠ 0 :=
      determinant_ne_zero_of_endpointClear p.stop jClear
    have joinDetNeNxt : scalarDeterminant n (nxt.eval nxt.start) ≠ 0 := by
      have eqMat := Purelib.LinearAlgebra.Matrix.matrix_ext entries
      rw [← eqMat]
      exact joinDetNeP
    .clearJoin startGe startLt
      (segmentOn pw ⟨⟨startPoint, p.stop, startLt.le⟩, startLt⟩ startGe le_rfl startDetNe joinDetNeP)
      (prepareInventoryFrom tw nxt.start le_rfl (chainHeadOrdered rest) joinDetNeNxt endDetNe)
  | p, nxt :: _, .cons _ h bounds entries rest, .singularJoin pw _ _ _ jw tw,
      startPoint, startGe, startLt, startDetNe, endDetNe =>
    match hL : findClearCut p.determinant startPoint p.stop startLt with
    | none => by
      exfalso
      obtain ⟨_, eq, _, _⟩ := findClearCut_eq_some_of_nonzero p.determinant pw.detNonzero startPoint p.stop startLt
      rw [hL] at eq
      cases eq
    | some ⟨lCut, sLtL, lLtStop, _⟩ =>
      match hR : findClearCut nxt.determinant nxt.start nxt.stop (chainHeadOrdered rest) with
      | none => by
        exfalso
        obtain ⟨_, eq, _, _⟩ := findClearCut_eq_some_of_nonzero nxt.determinant tw.headDetNonzero
          nxt.start nxt.stop (chainHeadOrdered rest)
        rw [hR] at eq
        cases eq
      | some ⟨rCut, startLtR, rLtStop, _⟩ =>
        match hJ : resolveJoinCrossing p nxt h rest.headHermitian bounds entries clearanceBudget
            jw.requiredJoinDepth lCut rCut (startGe.trans sLtL.le) lLtStop startLtR rLtStop.le with
        | .obstructed _ | .inconclusive _ _ _ => by
          exfalso
          obtain ⟨_, eq, _, _⟩ := jw.resolve_cuts (Nat.le_refl _) lCut rCut
            (startGe.trans sLtL.le) lLtStop startLtR rLtStop.le
          rw [hJ] at eq
          cases eq
        | .transverse joinModel =>
          have cutBounds : lCut ≤ joinModel.cuts.leftCut ∧ joinModel.cuts.rightCut ≤ rCut := by
            obtain ⟨m, eq, h1, h2⟩ := jw.resolve_cuts (Nat.le_refl _) lCut rCut
              (startGe.trans sLtL.le) lLtStop startLtR rLtStop.le
            rw [hJ] at eq
            cases eq
            exact ⟨h1, h2⟩
          have startLtCut : startPoint < joinModel.cuts.leftCut := sLtL.trans_le cutBounds.1
          have rightCutLtStop : joinModel.cuts.rightCut < nxt.stop := cutBounds.2.trans_lt rLtStop
          have regular := joinModel.cuts_regular
          .singularJoin startGe startLt joinModel ⟨startLtCut.le, rightCutLtStop⟩
            (segmentOn pw ⟨⟨startPoint, joinModel.cuts.leftCut, startLtCut.le⟩, startLtCut⟩
              startGe joinModel.cuts.leftCut_lt.le startDetNe regular.1)
            (prepareInventoryFrom tw joinModel.cuts.rightCut joinModel.cuts.rightCut_gt.le rightCutLtStop
              regular.2 endDetNe)

/-- Build a complete certified `IsolatedPathInventory` for any checked chain carrying an `IsolatedPathWitness`
(handling arbitrary clear joins and singular transverse joins) via central-third Sturm subdivision. -/
@[expose] def prepareInventory {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (w : IsolatedPathWitness chain) : IsolatedPathInventory chain :=
  prepareInventoryFrom w.path piece.start le_rfl (chainHeadOrdered chain)
    (determinant_ne_zero_of_endpointClear piece.start w.startClear)
    (determinant_ne_zero_of_endpointClear chain.lastPiece.stop w.endClear)

/-- The Sturm-subdivided inventory for any `IsolatedPathWitness` telescopes to the exact endpoint inertia drop. -/
theorem prepareInventory_signedFlow {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : IsolatedPathWitness chain) :
    (prepareInventory w).signedFlow =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int) :=
  (prepareInventory w).signedFlow_eq_inertia_diff

end SturmMesh

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
