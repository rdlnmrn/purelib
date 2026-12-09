module

import Purelib.Examples.LinearAlgebra.SpectralFlow
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Atlas
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Souriau
import Purelib.LinearAlgebra.SpectralFlow.Maslov.AtlasComparison
import Purelib.LinearAlgebra.SpectralFlow.Maslov.ReferenceChange
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Additivity
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Kashiwara
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.SturmLiouville
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Stabilization
import Purelib.LinearAlgebra.Symplectic.GraphPath

/-! Algebraic Maslov multiplicities, chart singularities, and joins on explicit frame paths. -/

namespace TestPurelib.LinearAlgebra.SpectralFlow.MaslovAlgebraic

open Purelib.Examples.LinearAlgebra.SpectralFlow
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrix_ext)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity matrixVector mul scaleIdentity)
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Algebraic
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

local instance (priority := high) : BEq Int := ⟨fun a b => @decide _ (Int.decEq a b)⟩

private def checkGraph {n : Nat} (p : RawPiece n) (expected : List (Nat × Int)) : IO Unit := do
  match checkPiece p with
  | .valid ordered h =>
    let frame := ofHermitianPiece p ordered h
    if nz : (detPoly (crossingFormPiece frame)).isZero = false then
      let inventory := maslovPieceInventory frame nz
      unless inventory.inventory.events.map (fun e => (e.detOrder, e.jump)) == expected do
        throw (IO.userError "incorrect multiplicity or signed Maslov jump on graph")
      for event in inventory.inventory.events do
        match MaslovEvent.bisect event with
        | .exact .. => throw (IO.userError "irrational graph event acquired a rational root")
        | .narrowed finer .. =>
          unless finer.detOrder == event.detOrder && finer.jump == event.jump do
            throw (IO.userError "Maslov bisection changed multiplicity or jump")
    else throw (IO.userError "identically singular crossing form")
  | _ => throw (IO.userError "invalid Hermitian graph")

private def checkSingle {n : Nat} (frame : LagrangianPiece n) (events : Nat) (total : Int) : IO Unit := do
  if nz : (detPoly (crossingFormPiece frame)).isZero = false then
    let all : CrossingDeterminantsNonzero [frame] := fun _ member => by
      cases member with
      | head => exact nz
      | tail _ h => cases h
    let inventory := maslovChainInventory (.single frame) all
    unless inventory.events == events && inventory.jumps == total do
      throw (IO.userError "single-piece crossing inventory has incorrect signed or unsigned total")
  else throw (IO.userError "identically singular frame fixture")

/-- A lower shear can destroy vertical clearance while preserving the horizontal block. -/
private def checkChartFailure : IO Unit := do
  let p : RawPiece 1 := ⟨-2, -1/2, matrixOfFn fun _ _ => polyLinear 1 0⟩
  match checkPiece p with
  | .valid ordered h =>
    let frame := ofHermitianPiece p ordered h
    let ident := identity (K := Canonical) (n := 1)
    let shear := SymplecticBlock.lowerShear ident (by
      apply (isHermitian_iff_adjoint _).mpr
      exact adjoint_identity)
    checkSingle frame 0 0
    checkSingle (frame.applySymplectic shear) 1 (-1)
  | _ => throw (IO.userError "invalid scalar chart fixture")

/-- A shared zero of the two polynomial pieces contributes exactly one join event. -/
private def checkJoinedGraphs : IO Unit := do
  let entries := polyDiag2 (polyQuad 1 0 (-2)) (polyLinear 1 0)
  let a : RawPiece 2 := ⟨-2, 0, entries⟩
  let b : RawPiece 2 := ⟨0, 2, entries⟩
  match checkChain [a, b] with
  | .ok (.cons oa ha joined same (.single ob hb)) =>
    let chain := Chain.cons oa ha joined same (.single ob hb)
    let x := ofHermitianPiece a oa ha
    let y := ofHermitianPiece b ob hb
    if nx : (detPoly (crossingFormPiece x)).isZero = false then
      if ny : (detPoly (crossingFormPiece y)).isZero = false then
        let both : CrossingDeterminantsNonzero [x, y] := by
          intro q mem
          cases mem with
          | head => exact nx
          | tail _ mem =>
            cases mem with
            | head => exact ny
            | tail _ m => cases m
        let inv := maslovChainInventory (ofHermitianChain chain) both
        unless inv.events == 3 && inv.jumps == 1 do
          throw (IO.userError "the graph inventory failed to count the singular join exactly once")
      else throw (IO.userError "identically singular right graph")
    else throw (IO.userError "identically singular left graph")
  | .error _ => throw (IO.userError "invalid joined graphs")

/-- Opposite scalar bases force the graph connector to bypass the zero of their real interpolation. -/
private def checkGraphConnection : IO Unit := do
  let F := LagrangianFrame.horizontal 1
  let J := SymplecticBlock.jMatrix 1
  let G := ((F.applySymplectic J).applySymplectic J).applySymplectic
    (.lowerShear identity ((isHermitian_iff_adjoint _).mpr adjoint_identity))
  let det := Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant 1
  if f : det (F.shearHorizontal 0) ≠ 0 then
    if g : det (G.shearHorizontal 0) ≠ 0 then
      let r := (GraphPath.connect (F.graphCoordinates 0 f) (G.graphCoordinates 0 g) 7).val
      let p := r.path
      let pieces := r.first :: r.tail
      unless p.startParam == 7 && p.startX 0 0 == 1 && p.startY 0 0 == 0 && p.stopX 0 0 == -1 &&
          p.stopY 0 0 == -1 && decide (0 < r.gap) &&
          pieces.all (fun q => decide (q.evalX ((q.start + q.stop) / 2) 0 0 ≠ 0)) do
        throw (IO.userError "graph connector lost an endpoint basis or passed through a singular horizontal block")
    else throw (IO.userError "singular destination in graph connector fixture")
  else throw (IO.userError "singular origin in graph connector fixture")

/-- Wall signatures of transverse triples, permutations and repeated frames in two ambient dimensions. -/
private def checkWall (n : Nat) : IO Unit := do
  let vert := LagrangianFrame.vertical n
  let horiz := LagrangianFrame.horizontal n
  let ident := identity (K := Canonical) (n := n)
  let diag := LagrangianFrame.ofHermitian ident ((isHermitian_iff_adjoint _).mpr adjoint_identity)
  let tau := kashiwaraIndex vert horiz diag
  unless tau == (n : Int) && kashiwaraIndex horiz vert diag == -tau &&
      kashiwaraIndex horiz diag vert == tau && kashiwaraIndex diag diag horiz == 0 do
    throw (IO.userError "Wall signature, orientation or radical mismatch")
  let rotation := SymplecticBlock.jMatrix n
  let other := diag.applySymplectic rotation
  let shear := SymplecticBlock.lowerShear ident ((isHermitian_iff_adjoint _).mpr adjoint_identity)
  let frames := [vert, horiz, diag, other]
  let chart := LagrangianFrame.commonGraphChart frames
  for item in frames.attach do
    let frame := item.val
    let H := frame.graphOperator chart.val (chart.property frame item.property)
    let recovered := mul H.val (frame.shearHorizontal chart.val)
    let indices := List.ofFn (fun i : Fin n => i)
    unless indices.all (fun i => indices.all (fun j => recovered i j == frame.y i j)) do
      throw (IO.userError "the common graph chart failed to recover a vertical block")
  unless tau - kashiwaraIndex vert horiz other + kashiwaraIndex vert diag other -
      kashiwaraIndex horiz diag other == 0 &&
      kashiwaraIndex (vert.applySymplectic shear) (horiz.applySymplectic shear) (diag.applySymplectic shear) == tau do
    throw (IO.userError "Wall cocycle or symplectic action changed the triple signature")

/-- Matching determinant rays at two distinct frames need not survive a symplectic change of coordinates. -/
private def checkRayClosure : IO Unit := do
  let ident := identity (K := Canonical) (n := 2)
  let diagonal (a b : Canonical) := matrixOfFn fun i j : Fin 2 =>
    if i = j then (if i.val = 0 then a else b) else 0
  let first := diagonal 1 0
  let last := diagonal 0 1
  unless souriauRay ident first == souriauRay ident last &&
      souriauRay ident (diagonal 2 0) != souriauRay ident (diagonal 1 1) do
    throw (IO.userError "the lower shear should separate the two equal endpoint rays")

/-- A nonreal diagonal change followed by an upper shear carries an index-one loop to singular endpoints. -/
private def checkClosedSymplectic : IO Unit := do
  let path := maslovU1ClosedLoop
  let neg := scaleIdentity (n := 1) (-1 : Canonical)
  let closed : path.FrameClosure :=
    ⟨neg, by decide +kernel, by apply matrix_ext; decide +kernel,
      by apply matrix_ext; decide +kernel⟩
  let A := scaleIdentity (n := 1) (⟨1, 1⟩ : Canonical)
  let B := scaleIdentity (n := 1) (⟨1/2, -1/2⟩ : Canonical)
  have inv : mul B A = identity := by apply matrix_ext; decide +kernel
  let chart := (SymplecticBlock.diagonalChange A B inv).upperShearAfter _
    (Diagonalization.realScalarIdentity_hermitian (n := 1) 2)
  let moved := path.applySymplectic chart
  let index : {i : Int // i = closedMaslovIndex path (souriauRay_of_frameClosure closed)} :=
    ⟨closedMaslovIndex moved (souriauRay_of_frameClosure (closed.applySymplectic chart)),
      closedMaslovIndex_symplectic path closed chart⟩
  unless moved.startX 0 0 == 0 && moved.stopX 0 0 == 0 && index.val == 1 do
    throw (IO.userError "the symplectic image of the antiperiodic index-one loop lost its index or singular endpoints")

/-- Compare both executable Souriau constructions with the algebraic total using derived endpoint gaps. -/
private def checkSouriau : IO Unit := do
  let h : RawPiece 1 := ⟨-1, 1, matrixOfFn fun _ _ => polyLinear 1 0⟩
  match checkPiece h with
  | .valid ordered herm =>
    let p := ofHermitianPiece h ordered herm
    let path := LagrangianPath.single p
    let ref := LagrangianFrame.vertical 1
    let q := p.applySymplectic ref.referenceToVertical
    let gap (r : LagrangianPiece 1) (t : Rational) :=
      {g : Rational // 0 < g ∧ ∀ v, g * vector v ≤ vector (matrixVector (r.evalX t) v)}
    let read (r : LagrangianPiece 1) : IO (gap r r.start × gap r r.stop) := do
      let d := detPoly (yGramPiece r)
      unless (d.eval r.start != 0 || d.eval r.stop != 0) &&
          Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 d ⟨⟨r.start, r.stop, r.ordered.le⟩, r.ordered⟩ == 0 do
        throw (IO.userError "vertical chart lost Sturm clearance")
      if lo : (detPoly (crossingFormPiece r)).eval r.start ≠ 0 then
        if hi : (detPoly (crossingFormPiece r)).eval r.stop ≠ 0 then
          let a := horizontalGapOfRegularCrossing r r.start lo
          let b := horizontalGapOfRegularCrossing r r.stop hi
          pure (a, b)
        else throw (IO.userError "singular final graph")
      else throw (IO.userError "singular initial graph")
    let (a, b) ← read p
    let (c, d) ← read q
    let index := maslovIndex path _ _ a.property.1 b.property.1 a.property.2 b.property.2
    let relative := maslovIndexRel path ref _ _ c.property.1 d.property.1 c.property.2 d.property.2
    checkSingle p 1 index
    checkSingle q 1 relative
    unless index == 1 && relative == index do
      throw (IO.userError "ordinary and vertical-relative Souriau indices disagree on the upward crossing")
  | _ => throw (IO.userError "invalid upward Hermitian graph")

/-- The two summands have singularities at opposite outer endpoints and one upward interior crossing. -/
private def checkDirectSum : IO Unit := do
  let p : RawPiece 1 := ⟨0, 1, matrixOfFn fun _ _ => polyQuad 2 (-1) 0⟩
  let q : RawPiece 1 := ⟨0, 1, matrixOfFn fun _ _ => polyLinear 1 (-1)⟩
  match checkPiece p, checkPiece q with
  | .valid op hp, .valid oq hq =>
    let a := ofHermitianPiece p op hp
    let b := ofHermitianPiece q oq hq
    checkSingle a 1 1
    checkSingle b 0 0
    checkSingle (a.directSum b rfl rfl) 1 1
  | _, _ => throw (IO.userError "invalid block-sum graph fixture")

private def chartProofs {n : Nat} (p : LagrangianPiece n) :
    IO (PLift (VerticalSturmClear p ∧ (detPoly (crossingFormPiece p)).isZero = false)) := do
  letI : Decidable (VerticalSturmClear p) := by unfold VerticalSturmClear; infer_instance
  if clear : VerticalSturmClear p then
    if nz : (detPoly (crossingFormPiece p)).isZero = false then pure ⟨clear, nz⟩
    else throw (IO.userError "identically singular chart crossing polynomial")
  else throw (IO.userError "the chart failed its vertical Sturm clearance test")

/-- Both outer endpoints and the join are singular. A shear flips a constant direction
and shifts both inward counts by one, leaving the downward join crossing unchanged. -/
private def checkSingularShear : IO Unit := do
  let a := polyQuad 1 (-1) 0 * polyLinear 2 (-1)
  let coeff := polyDiag2 a (polyLinear 0 (-2))
  let p : RawPiece 2 := ⟨0, 1/2, coeff⟩
  let q : RawPiece 2 := ⟨1/2, 1, coeff⟩
  match checkPiece p, checkPiece q with
  | .valid op hp, .valid oq hq =>
    let x := ofHermitianPiece p op hp
    let y := ofHermitianPiece q oq hq
    let path := LagrangianPath.cons x y rfl rfl rfl (.single y)
    let idHerm := (isHermitian_iff_adjoint (identity (K := Canonical) (n := 2))).mpr adjoint_identity
    let shear := SymplecticBlock.lowerShear identity idHerm
    let checkPair {u v : LagrangianPiece 2} (chain : LagrangianPath [u, v]) (enter leave : Nat) : IO Unit := do
      let a ← chartProofs u
      let b ← chartProofs v
      let valid : CrossingDeterminantsNonzero [u, v] := by
        intro r m
        cases m with
        | head => exact a.down.2
        | tail _ m =>
          cases m with
          | head => exact b.down.2
          | tail _ m => cases m
      let inv := maslovChainInventory chain valid
      unless inv.first.enter == enter && inv.last.leave == leave && inv.events == 1 && inv.jumps == -1 do
        throw (IO.userError "incorrect one-sided counts or signed join under a lower shear")
    checkPair path 1 2
    checkPair (path.applySymplectic shear) 0 1
  | _, _ => throw (IO.userError "invalid singular lower-shear graph")

/-- The chart rotation sees the zero of `Y=1+t`.
Its Wall correction removes that crossing, and the two halves at the singular join count once. -/
private def checkAtlas : IO Unit := do
  let coeff := matrixOfFn fun _ _ : Fin 1 => polyLinear 1 0
  let p : RawPiece 1 := ⟨-2, -1/2, coeff⟩
  let q : RawPiece 1 := ⟨-1/2, 0, coeff⟩
  let r : RawPiece 1 := ⟨0, 1, coeff⟩
  match checkPiece p, checkPiece q, checkPiece r with
  | .valid op hp, .valid oq hq, .valid ordr hr =>
    let initial := SymplecticBlock.lowerShear identity ((isHermitian_iff_adjoint _).mpr adjoint_identity)
    let a := (ofHermitianPiece p op hp).applySymplectic initial
    let b := (ofHermitianPiece q oq hq).applySymplectic initial
    let c := (ofHermitianPiece r ordr hr).applySymplectic initial
    let turn := SymplecticBlock.jMatrix 1
    let idChart := SymplecticBlock.id 1
    let u ← chartProofs (a.applySymplectic turn)
    let v ← chartProofs (b.applySymplectic idChart)
    let w ← chartProofs (c.applySymplectic idChart)
    let first : ChartSegment 1 := ⟨a, turn, u.down.1, u.down.2⟩
    let middle : ChartSegment 1 := ⟨b, idChart, v.down.1, v.down.2⟩
    let last : ChartSegment 1 := ⟨c, idChart, w.down.1, w.down.2⟩
    let path := LagrangianPath.cons a b rfl rfl rfl (.cons b c rfl rfl rfl (.single c))
    let atlas : SymplecticAtlas 1 := ⟨first, [middle, last], path⟩
    unless first.localTwice == 2 && middle.localTwice == 1 && last.localTwice == 1 && first.correctedTwice == 0 &&
        atlasMaslovTotalTwice atlas == 2 do
      throw (IO.userError "atlas must cancel the spurious crossing at t=-1 and retain the crossing at t=0")
    if da : scalarDeterminant 1 path.startX ≠ 0 then
      if db : scalarDeterminant 1 path.stopX ≠ 0 then
        let ga := endpointGapOfDeterminant path.startX da
        let gb := endpointGapOfDeterminant path.stopX db
        let index := maslovIndex path _ _ ga.gapPos gb.gapPos ga.bound gb.bound
        unless index == 1 && atlasMaslovTotal atlas da db == index do
          throw (IO.userError "chart-switching count disagrees with the original Souriau path")
      else throw (IO.userError "chart-switching path is singular at the stop")
    else throw (IO.userError "chart-switching path is singular at the start")
  | _, _, _ => throw (IO.userError "invalid chart-switching path")

/-- Check the propagated Dirichlet frame and the inertia of the original operator in the same fixture. -/
private def checkSpatial {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0)
    (value flux : Rational) (negative : Nat) : IO Unit := do
  let spatial := sturmLiouvillePath b c hc
  let d := Diagonalization.build (jacobiMatrix b c) (jacobiMatrix_hermitian b c)
  unless spatial.stopX 0 0 == (⟨value, 0⟩ : Canonical) && spatial.stopY 0 0 == (⟨flux, 0⟩ : Canonical) &&
      d.signCounts.negative == negative && sturmLiouvilleMaslovTotal b c hc == (negative : Int) do
    throw (IO.userError "Jacobi transfer endpoint, spatial Maslov count or negative inertia mismatch")

/-- Check open relative symplectic invariance, open stabilization, and direct Souriau discrete Morse–Maslov. -/
private def checkExtendedContracts : IO Unit := do
  -- 1. Open relative symplectic invariance: (path, V) and (J·path, J·V) agree.
  let h : RawPiece 1 := ⟨-1, 1, matrixOfFn fun _ _ => polyLinear 1 0⟩
  match checkPiece h with
  | .valid ordered herm =>
    let path := LagrangianPath.single (ofHermitianPiece h ordered herm)
    let V := LagrangianFrame.vertical 1
    let J := SymplecticBlock.jMatrix 1
    let pv := path.applySymplectic V.referenceToVertical
    let ps := (path.applySymplectic J).applySymplectic (V.applySymplectic J).referenceToVertical
    if d1 : scalarDeterminant 1 pv.startX ≠ 0 then
      if d2 : scalarDeterminant 1 pv.stopX ≠ 0 then
        if d3 : scalarDeterminant 1 ps.startX ≠ 0 then
          if d4 : scalarDeterminant 1 ps.stopX ≠ 0 then
            let pa := endpointGapOfDeterminant pv.startX d1
            let pb := endpointGapOfDeterminant pv.stopX d2
            let sa := endpointGapOfDeterminant ps.startX d3
            let sb := endpointGapOfDeterminant ps.stopX d4
            let r1 := maslovIndexRel path V pa.gap pb.gap pa.gapPos pb.gapPos pa.bound pb.bound
            let r2 := maslovIndexRel (path.applySymplectic J) (V.applySymplectic J)
              sa.gap sb.gap sa.gapPos sb.gapPos sa.bound sb.bound
            have _ := maslovIndexRel_symplectic path V J pa pb sa sb
            unless r1 == 1 && r2 == r1 do
              throw (IO.userError "open relative Maslov index failed symplectic invariance under J")
          else throw (IO.userError "singular transformed stop")
        else throw (IO.userError "singular transformed start")
      else throw (IO.userError "singular stop")
    else throw (IO.userError "singular start")
    -- 2. Open stabilization invariance with transverse stationary frame H = horizontal 1.
    let H := LagrangianFrame.horizontal 1
    if dx1 : scalarDeterminant 1 path.startX ≠ 0 then
      if dx2 : scalarDeterminant 1 path.stopX ≠ 0 then
        if dh : scalarDeterminant 1 H.x ≠ 0 then
          let ga := endpointGapOfDeterminant path.startX dx1
          let gb := endpointGapOfDeterminant path.stopX dx2
          let gf := endpointGapOfDeterminant H.x dh
          let stab := path.stabilize H
          if ds1 : scalarDeterminant 2 stab.startX ≠ 0 then
            if ds2 : scalarDeterminant 2 stab.stopX ≠ 0 then
              let sa := endpointGapOfDeterminant stab.startX ds1
              let sb := endpointGapOfDeterminant stab.stopX ds2
              have _ := maslovIndex_stabilize path H ga.gap gb.gap gf.gap
                ga.gapPos gb.gapPos gf.gapPos ga.bound gb.bound gf.bound
              let iOrig := maslovIndex path ga.gap gb.gap ga.gapPos gb.gapPos ga.bound gb.bound
              let iStab := maslovIndex stab sa.gap sb.gap sa.gapPos sb.gapPos sa.bound sb.bound
              unless iStab == iOrig && iOrig == 1 do
                throw (IO.userError "open Maslov stabilization changed the index")
            else throw (IO.userError "singular stabilized stop")
          else throw (IO.userError "singular stabilized start")
        else throw (IO.userError "singular horizontal frame")
      else throw (IO.userError "singular stop for stabilization")
    else throw (IO.userError "singular start for stabilization")
  | _ => throw (IO.userError "invalid upward fixture")
  -- 3. Direct open Souriau index for a 2x2 regular Jacobi operator equals negative inertia (1).
  let b : Fin 2 → Rational := fun i => if i.val = 0 then 0 else -1
  let c : Fin 1 → Rational := fun _ => 1
  let hc : ∀ k, c k ≠ 0 := fun _ => by decide
  if reg : scalarDeterminant 2 (jacobiMatrix b c) ≠ 0 then
    let atlas := sturmLiouvilleAtlas b c hc
    if lo : scalarDeterminant 1 atlas.path.startX ≠ 0 then
      have hi : scalarDeterminant 1 atlas.path.stopX ≠ 0 := sturmLiouvilleAtlas_stopX_ne_zero b c hc reg
      let ga := endpointGapOfDeterminant atlas.path.startX lo
      let gb := endpointGapOfDeterminant atlas.path.stopX hi
      have _ := discrete_morse_souriau_eq_negative_inertia b c hc reg
      let idx := maslovIndex atlas.path ga.gap gb.gap ga.gapPos gb.gapPos ga.bound gb.bound
      let neg := (Diagonalization.build (jacobiMatrix b c) (jacobiMatrix_hermitian b c)).signCounts.negative
      unless idx == 1 && neg == 1 do
        throw (IO.userError "direct Souriau discrete Morse–Maslov mismatch on 2x2 Jacobi fixture")
    else throw (IO.userError "singular Jacobi start")
  else throw (IO.userError "singular 2x2 Jacobi matrix")
  -- 4. Anchor closed-atlas comparison and closed additivity contracts.
  let _ := @atlasMaslovTotalTwiceRel_eq_twice_closedMaslovIndex
  let _ := @atlasMaslovTotalTwice_div_two_eq_closedMaslovIndex
  let _ := @closedMaslovIndex_concat
  let _ := @closedMaslovIndex_directSum

/-- Exercise crossings and tangencies of the retained graph frames in dimensions one and two. -/
public def check : IO Unit := do
  let p := polyQuad 1 0 (-2)
  checkGraph (⟨1, 2, matrixOfFn fun _ _ => p⟩ : RawPiece 1) [(1, 1)]
  checkGraph (⟨1, 2, polyDiag2 p (polyLinear 1 5)⟩ : RawPiece 2) [(1, 1)]
  checkGraph (⟨1, 2, polyDiag2 p p⟩ : RawPiece 2) [(2, 2)]
  let tangent := p * p
  let mixed := DensePolynomial.scale (⟨0, 1⟩ : Canonical) tangent
  checkGraph (⟨1, 2, polyMat2 tangent mixed (-mixed) (tangent + polyQuad 1 0 (-3))⟩ : RawPiece 2) [(2, 0), (1, 1)]
  checkChartFailure
  checkSingularShear
  checkJoinedGraphs
  checkSouriau
  checkDirectSum
  checkAtlas
  checkGraphConnection
  checkWall 1
  checkWall 2
  checkRayClosure
  checkClosedSymplectic
  checkSpatial (n := 3) (fun i => if i.val = 0 then 0 else if i.val = 1 then -1 else 2)
    (fun i => if i.val = 0 then 1 else -2) (fun i => by split <;> decide) (-1) (1/2) 1
  checkSpatial (n := 5) (fun i => if i.val = 4 then 2 else 0)
    (fun i => if i.val % 2 = 0 then -1 else 1) (fun i => by split <;> decide) 2 (-1) 2
  checkExtendedContracts

end TestPurelib.LinearAlgebra.SpectralFlow.MaslovAlgebraic
