module

import Purelib.Polynomial.Dense.Rational.Roots.Affine
import Purelib.Polynomial.Dense.Rational.Roots.Addition
import Purelib.Polynomial.Dense.Rational.Roots.Composition
import Purelib.Polynomial.Dense.Rational.Roots.Derivative
import Purelib.Polynomial.Dense.Rational.Roots.Product
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicChain
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Join
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Path
import Purelib.Examples.LinearAlgebra.SpectralFlow

/-! Signed crossing, tangency, and path-inventory checks on generated Sturm meshes. -/

namespace TestPurelib.LinearAlgebra.SpectralFlow.SturmMesh

open Purelib.Polynomial
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric.Depth (geometricDepth)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Examples.LinearAlgebra.SpectralFlow

/-- Compile-time check: monotonicity in depth and exact readback for `SturmMesh.prepare` and `segment`. -/
theorem check_segment_readback {n budget : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : IsolatedPieceWitness budget piece hermitian) (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0)
    (depth : Nat)
    (hd : geometricDepth (piece.stop - piece.start) w.cellWidth ≤ depth) :
    let cell : Purelib.Data.Rat.Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
    let nz := Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne
      (fun h => lc ((realEventPolynomial_zero piece _).mp h))
    (∃ seg, SturmMesh.prepare piece hermitian budget nz depth cell = .certified seg) ∧
      SturmMesh.prepare piece hermitian budget nz
        (geometricDepth (piece.stop - piece.start) w.cellWidth) cell =
          .certified (SturmMesh.segment w ordered lc uc) := by
  refine ⟨?_, SturmMesh.segment_eq_prepare w ordered lc uc⟩
  obtain ⟨seg, hOk, _⟩ := SturmMesh.prepare_succeeds_ge w ordered _ lc uc hd
  exact ⟨seg, hOk⟩

/-- Compile-time check: uniform-gap chains have zero signed spectral flow and full singular-join
`IsolatedPathWitness` inventories telescope via `SturmMesh.prepareInventory`. -/
theorem check_path_and_inventory {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (p :: tail)) (w : IsolatedPathWitness chain) :
    (SturmMesh.prepareInventory w).signedFlow =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int) :=
  SturmMesh.prepareInventory_signedFlow w

open Dense.Rational.Roots.FactorAt Scalar Scalar.AlgebraicEvent Scalar.AlgebraicInventory in
/-- Compile-time check: strengthened local factor laws, arbitrary-depth rational separation, and finite-chain flow. -/
theorem check_scalar_strengthenings : True := by
  let _ := @crossing_scale
  let _ := @crossing_neg
  let _ := @Dense.Rational.Roots.FactorAt.jump_eq_zero_iff
  let _ := @initialJump_add_terminalJump
  let _ := @jump_mul_symm
  let _ := @jump_regular_mul
  let _ := @crossing_add_of_eq_same_sign
  let _ := @order_sub
  let _ := @crossing_sub_of_lt
  let _ := @crossing_sub_of_gt
  let _ := @order_eq_iff_derivatives
  let _ := @jump_odd_derivative
  let _ := @isZero_outer_of_compose
  let _ := @Dense.Rational.RootCandidates.CellSearch.point?_eq_some_iff_le
  let _ := @EventBrackets.rationalRoots_separated
  let _ := @flow_eq_of_constant_sign
  let _ := @joined_flow_eq_of_constant_sign
  let _ := @chain_flow_eq_of_constant_sign
  let _ := @chain_flow_eq
  let _ := @Dense.HasRootOrder.eval_eq_zero_iff.{0}
  let _ := @Dense.HasRootOrder.mul.{0}
  let _ := @Dense.HasRootOrder.pow.{0}
  let _ := @Purelib.Algebra.Galois.RationalOrderedRoot.exists_distinct_root_of_cofactor_crossing
  let _ := @Purelib.RootIsolation.Sturm.Count.endpoints_clear_of_count_zero
  let _ := @Purelib.RootIsolation.Sturm.Count.multiplicity_pos_and_le
  let _ := @Purelib.RootIsolation.Sturm.Count.singleton_inhabited
  let _ := @Purelib.RootIsolation.Sturm.Count.singleton_subcell_count_cases
  let _ := @lowerSign_eq
  let _ := @AlgebraicEvent.jump_eq_zero_iff
  let _ := @AlgebraicEvent.jump_even
  let _ := @AlgebraicEvent.jump_odd
  let _ := @signs_eq_rational
  let _ := @jump_eq_rational
  let _ := @refine_signs
  let _ := @bisect
  let _ := @events_empty_iff
  let _ := @covers_unique
  let _ := @even_orders_zero_flow
  trivial

private def checkPieceFlow (pieces : List (RawPiece 1)) (expected : Int) (count : Nat)
    (mustSplit : Bool) : IO Unit := do
  let [p] := pieces | throw (IO.userError "expected one Hermitian piece")
  match checkPiece p with
  | .valid ord h =>
    let cell : Purelib.Data.Rat.Interval.Proper.Cell := ⟨⟨p.start, p.stop, ord.le⟩, ord⟩
    match hz : (realEventPolynomial p).isZero with
    | true => throw (IO.userError "expected a nonzero determinant")
    | false =>
      match SturmMesh.prepare p h 12 hz 6 cell with
      | .inconclusive _ _ _ => throw (IO.userError "Sturm mesh did not resolve")
      | .certified seg =>
        unless @decide _ (Int.decEq seg.signedFlow expected) && seg.events.length == count do
          throw (IO.userError "unexpected signed flow or number of isolated crossings")
        let mesh := meshOfIsolatedSegment seg le_rfl le_rfl
        if mustSplit && mesh.cells.length < 2 then
          throw (IO.userError "the two distinct crossings need separate cells")
  | _ => throw (IO.userError "invalid Hermitian fixture")

private abbrev Poly := Dense.Rational.Basic.CoordinatePolynomial
private abbrev Rat := Purelib.Data.Rat.Fraction.Rational
private abbrev Cell := Purelib.Data.Rat.Interval.Proper.Cell

open Purelib.LinearAlgebra.SpectralFlow.Scalar
open Dense.Rational.Roots

/-- Use the direct integer decision for signed event comparisons. -/
local instance (priority := high) : BEq Int := ⟨fun a b => @decide _ (Int.decEq a b)⟩

/-- Compare the original rational coordinates exactly. -/
local instance (priority := high) : BEq Rat := ⟨fun a b => decide (a = b)⟩

/-- Compare the actual ordered inventory and residual Sturm reading on one scalar interval. -/
private def checkScalar (p : Poly) (cell : Cell) (expected : List (Rat × Nat × Int))
    (missing : Nat) : IO Unit := do
  match analyze p cell with
  | .identicallyZero _ => throw (IO.userError "unexpected identically zero polynomial")
  | .finite _ es _ _ _ residual =>
    let observed := es.map fun e => (e.point, e.factor.order, e.factor.jump)
    unless observed == expected do throw (IO.userError "wrong ordered scalar events, powers or jumps")
    match residual with
    | .clear _ => unless missing == 0 do throw (IO.userError "missed residual event")
    | .missed n _ _ => unless n == missing do throw (IO.userError "wrong distinct residual count")

/-- Compare a transported certificate with a fresh extraction, including the actual normalized cofactor. -/
private def checkFactor {p : Poly} {r : Rat} (f : FactorAt p r) (order : Nat) (left right jump : Int) : IO Unit := do
  match h : p.isZero with
  | true => throw (IO.userError "expected a nonzero polynomial in the local factor check")
  | false =>
    let extracted := factorAt p h r
    unless f.cofactor.normalize.coeffs == extracted.cofactor.normalize.coeffs &&
        extracted.order == order && f.order == order && f.leftSign == left && f.rightSign == right &&
        extracted.jump == jump do
      throw (IO.userError "local factor disagrees with extraction or the expected order, signs or jump")

/-- Shared roots, zero and positive exponents, varying multipliers, and both affine orientations. -/
private def checkFactorArithmetic : IO Unit := do
  let p : Poly := ⟨[2, -1]⟩
  let f := factorAt p (by decide) (1/2)
  checkFactor (f.mul f) 2 1 1 0
  checkFactor (f.scale (c := 5) (by decide)) 1 (-1) 1 1
  checkFactor (f.scale (c := -3) (by decide)) 1 1 (-1) (-1)
  checkFactor f.neg 1 1 (-1) (-1)
  unless f.initialJump + f.terminalJump == f.jump do
    throw (IO.userError "half-endpoint jumps should sum to the local jump")
  checkFactor (factorAt (Dense.Power.power (0 : Poly) 0) (by decide) (1/2)) 0 1 1 0
  checkFactor (f.power 3) 3 (-1) 1 1
  let falling := factorAt (⟨[-2, 1]⟩ : Poly) (by decide) (1/2)
  checkFactor (f.mul (falling.power 2)) 3 (-1) 1 1
  checkFactor (falling.power 2) 2 1 1 0
  checkFactor (falling.power 3) 3 1 (-1) (-1)
  checkFactor (f.mul (factorAt (⟨[1, -1]⟩ : Poly) (by decide) (1/2))) 1 1 (-1) (-1)
  checkFactor (f.mul (factorAt (⟨[1, 0]⟩ : Poly) (by decide) (1/2))) 1 (-1) 1 1
  let backwards := factorAt p (by decide) (1 + (-2) * (1/4))
  let forwards := factorAt p (by decide) (0 + 2 * (1/4))
  checkFactor (backwards.affine (a := 1) (b := -2) (r := 1/4) (by decide)) 1 1 (-1) (-1)
  checkFactor ((backwards.power 2).affine (a := 1) (b := -2) (r := 1/4) (by decide)) 2 1 1 0
  checkFactor (forwards.affine (a := 0) (b := 2) (r := 1/4) (by decide)) 1 (-1) 1 1
  let frozen := factorAt p (by decide) (0 + 0 * (1/4))
  have regular := frozen.order_zero_iff.mpr (by decide)
  checkFactor (frozen.affine (a := 0) (b := 0) (r := 1/4) (.inr regular)) 0 (-1) (-1) 0
  unless (Dense.Rational.Substitution.Affine.subst p (1/2) 0).isZero do
    throw (IO.userError "a constant substitution at a root should give the zero polynomial")

/-- Check perturbation, cancellation, and formal differentiation against independent coefficient extraction. -/
private def checkLocalSums : IO Unit := do
  let square : Poly := ⟨[1, -2, 1]⟩
  let cubic : Poly := ⟨[1, -3, 3, -1]⟩
  let f := factorAt square (by decide) 1
  let g := factorAt cubic (by decide) 1
  if lt : f.order < g.order then
    checkFactor (f.addOfLT g lt) 2 1 1 0
  else throw (IO.userError "square and cube should have distinct orders")
  let opposite := factorAt (cubic - square) (by decide) 1
  if same : f.order = opposite.order then
    let rem := f.cofactor + opposite.cofactor
    match nz : rem.isZero with
    | true => throw (IO.userError "leading cancellation should leave a linear cofactor")
    | false => checkFactor (f.addOfEq opposite same (factorAt rem nz 1)) 3 (-1) 1 1
  else throw (IO.userError "both summands should have order two")
  let negated := factorAt (-square) (by decide) 1
  unless (square + -square).isZero && (f.cofactor + negated.cofactor).isZero do
    throw (IO.userError "complete cancellation should leave the zero polynomial")
  let doubled := factorAt (square + square) (by decide) 1
  unless doubled.order == 2 && doubled.cofactor.eval 1 == 2 do
    throw (IO.userError "adding two monic squares should give order two and leading coefficient two")
  checkFactor (f.addOfSameSign f rfl rfl) 2 1 1 0
  let simple := factorAt (⟨[-3, 3]⟩ : Poly) (by decide) 1
  let slope := simple.differentiate (by decide)
  checkFactor slope 0 (-1) (-1) 0
  unless slope.cofactor.eval 1 == -3 && simple.jump == -1 do
    throw (IO.userError "the simple downward crossing should have slope -3 and jump -1")
  let weighted := factorAt (⟨[-1, 1, 3, -5, 2]⟩ : Poly) (by decide) 1
  let differentiated := weighted.differentiate (by decide)
  checkFactor differentiated 2 (-1) (-1) 0
  unless differentiated.cofactor.eval 1 == -9 do
    throw (IO.userError "differentiating the triple root should multiply its leading coefficient by three")
  if h3 : 3 ≤ weighted.order then
    let third := weighted.differentiateIter 3 h3
    checkFactor third 0 (-1) (-1) 0
    unless weighted.jump == -1 do
      throw (IO.userError "odd-order triple root jump should match the third derivative sign")
  else throw (IO.userError "weighted polynomial should have order at least three")

/-- Compare nonlinear reparametrizations that reverse a crossing or turn back at the same outer root. -/
private def checkComposition (inner : Poly) (order : Nat) (left right jump : Int) : IO Unit := do
  let outer : Poly := ⟨[-1, 6, -12, 8]⟩
  let f := factorAt outer (by decide) (inner.eval 1)
  let displacement := inner - Dense.Basic.DensePolynomial.constant (inner.eval 1)
  match nz : displacement.isZero with
  | true => throw (IO.userError "expected a nonconstant inner polynomial")
  | false => checkFactor (f.compose (factorAt displacement nz 1)) order left right jump

/-- A constant inner value can give a regular constant or an identically zero composition. -/
private def checkConstantComposition : IO Unit := do
  let outer : Poly := ⟨[1, -2]⟩
  let atRoot := Dense.Rational.Composition.compose outer (⟨[0, 2]⟩ : Poly)
  let away := Dense.Rational.Composition.compose outer (⟨[0, 1]⟩ : Poly)
  unless atRoot.isZero do throw (IO.userError "a constant map to the outer root should vanish identically")
  checkFactor (factorAt away (by decide) 1) 0 (-1) (-1) 0

/-- Compare the ordered algebraic events, including multiplicity, crossing direction, and endpoint inertia drop. -/
private def checkAlgebraic (p : Poly) (c : Cell) (expected : List (Nat × Int)) : IO Unit := do
  if lo : p.eval c.interval.lower ≠ 0 then
    if hi : p.eval c.interval.upper ≠ 0 then
      let inventory := algebraicInventory p c lo hi
      unless inventory.events.map (fun e => (e.order, e.jump)) == expected do
        throw (IO.userError "wrong ordered multiplicities or jumps on algebraic cuts")
    else throw (IO.userError "singular upper fixture endpoint")
  else throw (IO.userError "singular lower fixture endpoint")

/-- Narrow a double irrational root by rational count alone, including the case of a shared endpoint. -/
private def checkRefinedTangency (p : Poly) (outer inner : Cell) : IO Unit := do
  if h : p.eval outer.interval.lower ≠ 0 ∧ p.eval outer.interval.upper ≠ 0 then
    let inv := algebraicInventory p outer h.1 h.2
    let [e] := inv.events | throw (IO.userError "expected one algebraic tangency")
    if fits : e.cell.interval.lower ≤ inner.interval.lower ∧ inner.interval.upper ≤ e.cell.interval.upper then
      if two : Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 p inner = 2 then
        let refined := e.refine inner fits two
        unless refined.cell.interval.lower == inner.interval.lower &&
            refined.cell.interval.upper == inner.interval.upper && refined.order == 2 && refined.jump == 0 do
          throw (IO.userError "refined cut should retain the double tangency")
      else throw (IO.userError "inner rational cut should contain one distinct root")
    else throw (IO.userError "inner cut lies outside the event")
  else throw (IO.userError "outer cut should have regular endpoints")

/-- A double irrational tangency precedes a triple upward crossing, and conjugate simple roots cancel. -/
private def checkAlgebraicInventory : IO Unit := do
  let a : Poly := ⟨[1, 0, -2]⟩
  let b : Poly := ⟨[1, 0, -3]⟩
  let c : Cell := ⟨⟨1, 2, by decide⟩, by decide⟩
  checkRefinedTangency (a * a) c ⟨⟨1, 3/2, by decide⟩, by decide⟩
  checkAlgebraic ((a * a) * ((b * b) * b)) c [(2, 0), (3, 1)]
  checkAlgebraic a ⟨⟨-2, 2, by decide⟩, by decide⟩ [(1, -1), (1, 1)]
  checkAlgebraic (⟨[0, -2]⟩ : Poly) c []
  let inv := algebraicInventory (a * a) c (by decide) (by decide)
  let [e] := inv.events | throw (IO.userError "expected one irrational tangency for bisection")
  match e.bisect with
  | .exact .. => throw (IO.userError "irrational tangency should not hit a rational midpoint")
  | .narrowed e1 _ _ _ _ =>
    unless e1.order == 2 && e1.jump == 0 && e1.cell.interval.width == e.cell.interval.width / 2 do
      throw (IO.userError "first bisection step should halve width and retain double tangency")
    match e1.bisect with
    | .exact .. => throw (IO.userError "second bisection of irrational root should stay narrowed")
    | .narrowed e2 _ _ _ _ =>
      unless e2.order == 2 && e2.jump == 0 && e2.cell.interval.width == e1.cell.interval.width / 2 do
        throw (IO.userError "second bisection step should halve width again")
  let midCube : Poly := ⟨[8, -36, 54, -27]⟩
  let invMid := algebraicInventory midCube c (by decide) (by decide)
  let [eMid] := invMid.events | throw (IO.userError "expected one rational triple root")
  match eMid.bisect with
  | .exact pt _ _ =>
    unless pt == 3/2 && eMid.order == 3 && eMid.jump == 1 do
      throw (IO.userError "midpoint bisection should detect exact rational root 3/2 of order 3")
  | .narrowed .. => throw (IO.userError "exact midpoint root should be detected immediately")

private def scalarPiece (a b : Rat) (coeffs : List Rat) : RawPiece 1 :=
  ⟨a, b, Purelib.LinearAlgebra.Matrix.matrixOfFn fun _ _ => ⟨coeffs.map fun c => ⟨c, 0⟩⟩⟩

/-- Compare both inventory engines with independently prepared endpoint matrices on a checked chain. -/
private def checkThreePieces (p1 p2 p3 : RawPiece 1) (rational expected : Int) : IO Unit := do
  let pieces : List (RawPiece 1) := [p1, p2, p3]
  match checkChain pieces, h1 : (polynomial p1).isZero, h2 : (polynomial p2).isZero, h3 : (polynomial p3).isZero with
  | .ok chain, false, false, false =>
    let nz : ∀ q ∈ pieces, (polynomial q).isZero = false := by
      intro q mq
      change q ∈ [p1, p2, p3] at mq
      cases mq with
      | head => exact h1
      | tail _ mq =>
        cases mq with
        | head => exact h2
        | tail _ mq =>
          cases mq with
          | head => exact h3
          | tail _ mq => cases mq
    let drop : Int := (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int)
    unless chainTotal chain nz == rational && chainAlgebraicTotal chain nz == expected && drop == expected do
      throw (IO.userError "wrong rational sum, algebraic sum, or matrix endpoint drop")
  | _, _, _, _ => throw (IO.userError "3-piece scalar chain should validate with nonzero polynomials")

/-- Inspect the actual event orders, translated jumps, and both boundary half-jumps. -/
private def checkBoundaryInventory (p : Poly) (cell : Cell) (lower upper : Nat)
    (events : List (Nat × Int)) (initial terminal : Int) : IO Unit := do
  match nz : p.isZero with
  | true => throw (IO.userError "unexpected zero polynomial in boundary fixture")
  | false =>
    let inv := fullAlgebraicInventory p nz cell
    let first := inv.boundary.lowerFactor
    let last := inv.boundary.upperFactor
    let actual := inv.interior.events.map fun e => (e.order, inv.eventJump e)
    let drop := FactorAt.negativeInertia (Purelib.Data.Rat.Sign.Basic.sign (p.eval cell.interval.lower)) -
      FactorAt.negativeInertia (Purelib.Data.Rat.Sign.Basic.sign (p.eval cell.interval.upper))
    unless first.order == lower && last.order == upper && actual == events &&
        first.initialJump == initial && last.terminalJump == terminal &&
        first.initialJump + inv.interiorTotal + last.terminalJump == drop do
      throw (IO.userError "wrong boundary orders, algebraic events, or endpoint total")

/-- Odd upper deflation reverses orientation, and a singular join cancels a triple irrational crossing. -/
private def checkSingularAlgebraic : IO Unit := do
  let t : Poly := ⟨[1, 0]⟩
  let l : Poly := ⟨[1, -1]⟩
  let u : Poly := ⟨[1, -2]⟩
  let mid : Cell := ⟨⟨1, 2, by decide⟩, by decide⟩
  checkBoundaryInventory ((l * l) * (⟨[1, 0, -2]⟩ : Poly) * (u * u * u)) mid 2 3 [(1, -1)] 0 1
  let thirdRoot : Poly := ⟨[1, 0, -3]⟩
  let tangency : Poly := ⟨[1, 0, -5]⟩
  let first := -(t * l * l * l)
  let middle := l * l * thirdRoot * thirdRoot * thirdRoot
  let last := tangency * tangency * (⟨[-1, 3]⟩ : Poly)
  checkBoundaryInventory first ⟨⟨0, 1, by decide⟩, by decide⟩ 1 3 [] 0 0
  checkBoundaryInventory middle mid 2 0 [(3, 1)] (-1) 0
  checkBoundaryInventory last ⟨⟨2, 3, by decide⟩, by decide⟩ 0 1 [(2, 0)] 0 0
  checkThreePieces (scalarPiece 0 1 first.coeffs) (scalarPiece 1 2 middle.coeffs) (scalarPiece 2 3 last.coeffs) (-1) 0

/-- Scalar roots, tangencies, missed irrational events and two different shared endpoint orders. -/
private def checkRationalInventory : IO Unit := do
  let unit : Cell := ⟨⟨0, 1, by decide⟩, by decide⟩
  let second : Cell := ⟨⟨1, 2, by decide⟩, by decide⟩
  let square : Poly := ⟨[1, -1, 1/4]⟩
  let cube : Poly := ⟨[1, -3/2, 3/4, -1/8]⟩
  let two : Poly := ⟨[1, -1, 2/9]⟩
  let irrational : Poly := ⟨[1, 0, -2]⟩
  checkScalar square unit [(1/2, 2, 0)] 0
  checkScalar cube unit [(1/2, 3, 1)] 0
  checkScalar (-cube) unit [(1/2, 3, -1)] 0
  checkScalar two unit [(1/3, 1, -1), (2/3, 1, 1)] 0
  checkScalar irrational unit [] 0
  checkScalar irrational second [] 1
  checkScalar irrational ⟨⟨-2, 2, by decide⟩, by decide⟩ [] 2
  checkScalar (irrational * irrational) second [] 1
  checkScalar ((irrational * irrational) * (⟨[1, -3/2]⟩ : Poly)) second [(3/2, 1, 1)] 1
  checkScalar (irrational * (⟨[1, -3/2]⟩ : Poly)) second [(3/2, 1, 1)] 1
  let endpoints : Poly := ⟨[1, -1, 0]⟩
  checkScalar endpoints unit [] 0
  let enter := (factorAt endpoints (by decide) 0).initialJump
  let leave := (factorAt endpoints (by decide) 1).terminalJump
  unless enter == -1 && leave == 1 do throw (IO.userError "wrong inertia changes at singular outer endpoints")
  let regular := joinAt (⟨[1, 1]⟩ : Poly) (⟨[-1, 1]⟩ : Poly) (by decide) (by decide) 0
  unless regular.jump == 0 do throw (IO.userError "regular continuous join changed inertia")
  let risingToPositive := joinAt (⟨[1, 0]⟩ : Poly) (⟨[2]⟩ : Poly) (by decide) (by decide) 0
  let endpointSum := risingToPositive.incoming.terminalJump + risingToPositive.outgoing.initialJump
  unless risingToPositive.jump == 1 && endpointSum == 1 do
    throw (IO.userError "zero and positive endpoint values have the same negative inertia")
  let step := joinAt (⟨[-1]⟩ : Poly) (⟨[2]⟩ : Poly) (by decide) (by decide) 0
  unless step.jump == 1 && step.incoming.terminalJump + step.outgoing.initialJump == 0 do
    throw (IO.userError "unequal endpoint inertias require a join correction")
  match analyze (0 : Poly) unit with
  | .identicallyZero _ => pure ()
  | .finite .. => throw (IO.userError "zero polynomial should be identically singular")
  let p : RawPiece 1 := ⟨0, 1, Purelib.LinearAlgebra.Matrix.matrixOfFn fun _ _ => ⟨[1, -1, 2/9]⟩⟩
  let depth := EventBrackets.rationalSeparationDepth p unit
  for d in [depth, depth+1] do
    let actual := EventBrackets.rootCoordinates (EventBrackets.prepare p unit d)
    unless actual == some [1/3, 2/3] do throw (IO.userError "Sturm mesh depth changed the ordered roots")
  let incoming : Poly := ⟨[1, 0, 0, 0]⟩
  let outgoing : Poly := ⟨[1, 0, 0]⟩
  let rising := joinAt incoming outgoing (by decide) (by decide) 0
  unless rising.incoming.order == 3 && rising.outgoing.order == 2 && rising.jump == 1 do
    throw (IO.userError "cubic-to-quadratic join should cross upwards once")
  let touch := joinAt (⟨[-1, 0]⟩ : Poly) (⟨[1, 0]⟩ : Poly) (by decide) (by decide) 0
  unless touch.jump == 0 do throw (IO.userError "absolute-value join should have zero flow")
  checkThreePieces (scalarPiece 0 1 [1, -1]) (scalarPiece 1 2 [-1, 4, -5, 2]) (scalarPiece 2 3 [1, -9/2, 5]) 1 1

/-- Check cancellation between two distinct crossings and the zero contribution of an isolated tangency. -/
public def check : IO Unit := do
  checkFactorArithmetic
  checkLocalSums
  checkConstantComposition
  checkComposition ⟨[-1, 3, -3, 3]⟩ 9 (-1) 1 1
  checkComposition ⟨[-1, 2, 1]⟩ 6 1 1 0
  checkRationalInventory
  checkAlgebraicInventory
  checkSingularAlgebraic
  checkPieceFlow twoRootClusterPath 0 2 true
  checkPieceFlow evenOrder2Path 0 1 false
  checkPieceFlow oddOrder3UpPath 1 1 false

end TestPurelib.LinearAlgebra.SpectralFlow.SturmMesh
