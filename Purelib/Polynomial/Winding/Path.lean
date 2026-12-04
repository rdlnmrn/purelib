module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Phase.Resolution
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Assembly
public import Purelib.Polynomial.Dense.Rational.Pair.Product
public import Purelib.Polynomial.Clearance.Pair.Product
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Division
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! General finite closed polynomial-edge winding paths, product additivity and deformation invariance. -/

public section

namespace Purelib.Polynomial.Winding.Path

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Pair.Product (productReal productImag eval_productReal eval_productImag)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

set_option genInjectivity false in
/-- One oriented polynomial edge `(realPart, imagPart)` on `[lower, upper]` with uniform sum-of-squares clearance. -/
structure ClearEdge where
  /-- Rational polynomial for the real coordinate. -/
  realPart : CoordinatePolynomial
  /-- Rational polynomial for the imaginary coordinate. -/
  imagPart : CoordinatePolynomial
  /-- Left endpoint of the parameter domain. -/
  lower : Rational
  /-- Right endpoint of the parameter domain. -/
  upper : Rational
  /-- Strict ordering `lower < upper`. -/
  proper : lower < upper
  /-- Orientation: `true` traverses `lower → upper`, `false` traverses `upper → lower`. -/
  forward : Bool
  /-- Positive uniform sum-of-squares clearance on `[lower, upper]`. -/
  clearance : Certificate realPart imagPart ⟨lower, upper, proper.le⟩

constructive_injectivity ClearEdge

namespace ClearEdge

/-- Starting rational parameter of the oriented edge. -/
@[expose] def startParam (edge : ClearEdge) : Rational :=
  if edge.forward then edge.lower else edge.upper

/-- Ending rational parameter of the oriented edge. -/
@[expose] def stopParam (edge : ClearEdge) : Rational :=
  if edge.forward then edge.upper else edge.lower

/-- Evaluate the edge at a rational parameter as a Gaussian rational. -/
@[expose] def evalAt (edge : ClearEdge) (t : Rational) : Canonical :=
  ⟨edge.realPart.eval t, edge.imagPart.eval t⟩

/-- Starting Gaussian value of the oriented edge. -/
@[expose] def startVal (edge : ClearEdge) : Canonical :=
  edge.evalAt edge.startParam

/-- Ending Gaussian value of the oriented edge. -/
@[expose] def stopVal (edge : ClearEdge) : Canonical :=
  edge.evalAt edge.stopParam

/-- Raw doubled Cauchy index along the oriented edge. -/
@[expose] def rawIndex (edge : ClearEdge) : Int :=
  Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart edge.startParam edge.stopParam

/-- Reverse the orientation of a clear edge. -/
@[expose] def reverse (edge : ClearEdge) : ClearEdge :=
  { edge with forward := !edge.forward }

/-- Reversing an edge swaps its start and stop values. -/
theorem reverse_startVal (edge : ClearEdge) : edge.reverse.startVal = edge.stopVal := by
  unfold reverse startVal stopVal startParam stopParam
  cases edge.forward <;> rfl

/-- Reversing an edge swaps its stop and start values. -/
theorem reverse_stopVal (edge : ClearEdge) : edge.reverse.stopVal = edge.startVal := by
  unfold reverse startVal stopVal startParam stopParam
  cases edge.forward <;> rfl

/-- Reversing an edge negates its raw Cauchy index. -/
theorem reverse_rawIndex (edge : ClearEdge) : edge.reverse.rawIndex = -edge.rawIndex := by
  unfold reverse rawIndex startParam stopParam
  cases edge.forward
  · exact Basic.cauchyIndex2_reverse edge.realPart edge.imagPart edge.upper edge.lower
  · exact Basic.cauchyIndex2_reverse edge.realPart edge.imagPart edge.lower edge.upper

/-- Quarter-sector phase of a Gaussian point. -/
@[expose] def pointQuarterPhase (z : Canonical) : Int :=
  Data.Sign.CauchyIndex.Phase.signQuarterPhase
    (Data.Sign.ofCoordinate z.re) (Data.Sign.ofCoordinate z.im)

/-- Every clear edge carries a modulo-four phase formula relating `rawIndex` to its endpoint quarter phases. -/
def phaseFormula (edge : ClearEdge) :
    { turns : Int // edge.rawIndex = pointQuarterPhase edge.stopVal - pointQuarterPhase edge.startVal + 4 * turns } :=
  let base := Phase.Resolution.phaseFormulaOfClearance edge.clearance edge.proper
  match hDir : edge.forward with
  | true =>
      ⟨base.turns, by
        unfold rawIndex startVal stopVal evalAt startParam stopParam pointQuarterPhase
        rw [hDir, ite_eq_left rfl, ite_eq_left rfl]
        exact base.index_eq⟩
  | false =>
      ⟨-base.turns, by
        unfold rawIndex startVal stopVal evalAt startParam stopParam pointQuarterPhase
        rw [hDir, ite_eq_right (by decide), ite_eq_right (by decide), Basic.cauchyIndex2_reverse]
        have hIdx := base.index_eq
        unfold Phase.Basic.endpointQuarterPhase at hIdx
        change -(Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart edge.lower edge.upper) = _
        rw [hIdx]
        ring1⟩

/-- Pointwise complex product of two clear edges on the same interval and orientation. -/
@[expose] def mul (left right : ClearEdge)
    (sameLower : left.lower = right.lower) (sameUpper : left.upper = right.upper)
    (_sameDir : left.forward = right.forward) : ClearEdge where
  realPart := productReal left.realPart left.imagPart right.realPart right.imagPart
  imagPart := productImag left.realPart left.imagPart right.realPart right.imagPart
  lower := left.lower
  upper := left.upper
  proper := left.proper
  forward := left.forward
  clearance :=
    let rightCert : Certificate right.realPart right.imagPart ⟨left.lower, left.upper, left.proper.le⟩ :=
      ⟨right.clearance.bound, right.clearance.positive, fun x inside =>
        right.clearance.lower x
          ⟨by change right.lower ≤ x; rw [← sameLower]; exact inside.1,
           by change x ≤ right.upper; rw [← sameUpper]; exact inside.2⟩⟩
    left.clearance.complexProduct rightCert
      (eval_productReal left.realPart left.imagPart right.realPart right.imagPart)
      (eval_productImag left.realPart left.imagPart right.realPart right.imagPart)

/-- Endpoint sign correction for the complex product of two Gaussian values. -/
@[expose] def productVertexCorrection (z w : Canonical) : Int :=
  (Data.Rat.Sign.Jump.signJump 1 ((z.re * w.im + z.im * w.re) * (z.im * w.im)) : Int)

/-- Edgewise product formula relating `(left.mul right).rawIndex` to `left.rawIndex + right.rawIndex`. -/
theorem mul_rawIndex (left right : ClearEdge)
    (sameLower : left.lower = right.lower) (sameUpper : left.upper = right.upper)
    (sameDir : left.forward = right.forward) :
    (left.mul right sameLower sameUpper sameDir).rawIndex =
      left.rawIndex + right.rawIndex -
        productVertexCorrection left.startVal right.startVal +
        productVertexCorrection left.stopVal right.stopVal := by
  cases left with
  | mk lR lI lLo lUp lProp lDir lCert =>
      cases right with
      | mk rR rI rLo rUp rProp rDir rCert =>
          dsimp only at sameLower sameUpper sameDir
          subst sameLower
          subst sameUpper
          subst sameDir
          have fwd := Product.Assembly.auxiliaryProductFormula_of_clearances lProp lCert rCert
            (eval_productReal lR lI rR rI) (eval_productImag lR lI rR rI)
          have corrEq (x : Rational) :
              (Product.Basic.auxiliaryEndpointCorrection2 lI rI (productImag lR lI rR rI) x : Int) =
              productVertexCorrection ⟨lR.eval x, lI.eval x⟩ ⟨rR.eval x, rI.eval x⟩ := by
            unfold Product.Basic.auxiliaryEndpointCorrection2 productVertexCorrection
            rw [eval_productImag]
          cases lDir with
          | true =>
              dsimp only [Product.Basic.AuxiliaryProductFormula] at fwd
              change Basic.Sturm.cauchyIndex2 (productReal lR lI rR rI) (productImag lR lI rR rI) lLo lUp =
                Basic.Sturm.cauchyIndex2 lR lI lLo lUp + Basic.Sturm.cauchyIndex2 rR rI lLo lUp -
                  productVertexCorrection ⟨lR.eval lLo, lI.eval lLo⟩ ⟨rR.eval lLo, rI.eval lLo⟩ +
                  productVertexCorrection ⟨lR.eval lUp, lI.eval lUp⟩ ⟨rR.eval lUp, rI.eval lUp⟩
              rw [fwd, corrEq lLo, corrEq lUp]
          | false =>
              have rev := fwd.reverse
              dsimp only [Product.Basic.AuxiliaryProductFormula] at rev
              change Basic.Sturm.cauchyIndex2 (productReal lR lI rR rI) (productImag lR lI rR rI) lUp lLo =
                Basic.Sturm.cauchyIndex2 lR lI lUp lLo + Basic.Sturm.cauchyIndex2 rR rI lUp lLo -
                  productVertexCorrection ⟨lR.eval lUp, lI.eval lUp⟩ ⟨rR.eval lUp, rI.eval lUp⟩ +
                  productVertexCorrection ⟨lR.eval lLo, lI.eval lLo⟩ ⟨rR.eval lLo, rI.eval lLo⟩
              rw [rev, corrEq lUp, corrEq lLo]

/-- Positive-dot comparison formula on a single pair of synchronized clear edges. -/
theorem positiveDot_rawIndex (source target : ClearEdge)
    (sameLower : source.lower = target.lower) (sameUpper : source.upper = target.upper)
    (sameDir : source.forward = target.forward)
    (positive : ∀ t : Rational, source.lower ≤ t ∧ t ≤ source.upper →
      0 < source.realPart.eval t * target.realPart.eval t + source.imagPart.eval t * target.imagPart.eval t) :
    target.rawIndex = source.rawIndex +
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 source.startVal target.startVal -
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 source.stopVal target.stopVal := by
  cases source with
  | mk sR sI sLo sUp sProp sDir sCert =>
      cases target with
      | mk tR tI tLo tUp tProp tDir tCert =>
          dsimp only at sameLower sameUpper sameDir
          subst sameLower
          subst sameUpper
          subst sameDir
          have lineData := Comparison.Basic.LineData.of_positiveDot sCert tCert sProp positive
          have sL := sCert.eval_ne_zero ⟨Basic.le_refl _, sProp.le⟩
          have sU := sCert.eval_ne_zero ⟨sProp.le, Basic.le_refl _⟩
          cases sDir with
          | true =>
              have idx := lineData.index_eq sL sU
              unfold rawIndex startParam stopParam startVal stopVal evalAt
              rw [ite_eq_left rfl, ite_eq_left rfl]
              exact idx
          | false =>
              have idx := lineData.reverse.index_eq sU sL
              unfold rawIndex startParam stopParam startVal stopVal evalAt
              dsimp only
              rw [ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true)]
              exact idx

/-- Norm-dominance `normSq(w - z) < normSq(z)` implies strictly positive real dot product `0 < Re(z̄ w)`. -/
theorem positiveDot_of_normSq_lt {z w : Canonical} (dom : normSq (w - z) < normSq z) :
    0 < z.re * w.re + z.im * w.im := by
  have identity : (2 : Rational) * (z.re * w.re + z.im * w.im) =
      normSq z + normSq w - normSq (w - z) := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    change 2 * (z.re * w.re + z.im * w.im) =
      (z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im) -
        ((w.re - z.re) * (w.re - z.re) + (w.im - z.im) * (w.im - z.im))
    ring1
  have subPos : 0 < normSq z - normSq (w - z) := sub_pos_direct dom
  have sumPos : 0 < normSq z + normSq w - normSq (w - z) := by
    have h := add_pos_of_pos_of_nonneg_direct subPos (Gaussian.Norm.Basic.normSq_nonneg w)
    exact h.trans_eq (by ring1)
  rw [← identity] at sumPos
  exact pos_of_mul_pos_right_direct sumPos (show (0 : Rational) ≤ 2 by decide)

end ClearEdge

set_option genInjectivity false in
/-- Open chain of clear edges whose consecutive evaluated endpoints match exactly. -/
inductive ClearChain : Canonical → Canonical → Type where
  /-- Empty chain starting and ending at the same point. -/
  | nil (point : Canonical) : ClearChain point point
  /-- Prepend a clear edge whose starting value matches `start`. -/
  | cons {start stop : Canonical} (edge : ClearEdge) (start_eq : edge.startVal = start)
      (rest : ClearChain edge.stopVal stop) : ClearChain start stop

constructive_injectivity ClearChain

namespace ClearChain

/-- Sum of raw Cauchy indices along the open chain. -/
@[expose] def rawIndex : {start stop : Canonical} → ClearChain start stop → Int
  | _, _, .nil _ => 0
  | _, _, .cons edge _ rest => edge.rawIndex + rest.rawIndex

/-- Concatenate two compatible open chains. -/
@[expose] def append : {a b c : Canonical} → ClearChain a b → ClearChain b c → ClearChain a c
  | _, _, _, .nil _, right => right
  | _, _, _, .cons edge hS rest, right => .cons edge hS (rest.append right)

/-- Concatenation adds raw indices. -/
theorem rawIndex_append : {a b c : Canonical} → (left : ClearChain a b) → (right : ClearChain b c) →
    (left.append right).rawIndex = left.rawIndex + right.rawIndex
  | _, _, _, .nil _, right => by change right.rawIndex = 0 + right.rawIndex; omega0
  | _, _, _, .cons edge _ rest, right => by
      change edge.rawIndex + (rest.append right).rawIndex = (edge.rawIndex + rest.rawIndex) + right.rawIndex
      rw [rawIndex_append rest right]
      omega0

/-- Transport the stop vertex of an open clear chain along a vertex equality. -/
@[expose] def transportStop {a b b' : Canonical} (eq : b = b') (ch : ClearChain a b) : ClearChain a b' :=
  eq ▸ ch

private theorem rawIndex_transportStop {a b b' : Canonical} (eq : b = b') (ch : ClearChain a b) :
    (transportStop eq ch).rawIndex = ch.rawIndex := by
  cases eq; rfl

/-- Reverse an open chain from `start → stop` into `stop → start`. -/
@[expose] def reverse : {a b : Canonical} → ClearChain a b → ClearChain b a
  | _, _, .nil p => .nil p
  | a, _, .cons edge hS rest =>
      let tailNil : ClearChain edge.reverse.stopVal a :=
        transportStop (edge.reverse_stopVal.trans hS) (ClearChain.nil edge.reverse.stopVal)
      rest.reverse.append (.cons edge.reverse edge.reverse_startVal tailNil)

/-- Reversing an open chain negates its raw index. -/
theorem rawIndex_reverse : {a b : Canonical} → (chain : ClearChain a b) →
    chain.reverse.rawIndex = -chain.rawIndex
  | _, _, .nil _ => rfl
  | a, _, .cons edge hS rest => by
      unfold reverse
      rw [rawIndex_append, rawIndex_reverse rest]
      have tailRaw : (ClearChain.cons edge.reverse edge.reverse_startVal
          (transportStop (edge.reverse_stopVal.trans hS) (ClearChain.nil edge.reverse.stopVal))).rawIndex =
          -edge.rawIndex := by
        change edge.reverse.rawIndex +
          (transportStop (edge.reverse_stopVal.trans hS) (ClearChain.nil edge.reverse.stopVal)).rawIndex =
          -edge.rawIndex
        rw [edge.reverse_rawIndex, rawIndex_transportStop]
        change -edge.rawIndex + 0 = -edge.rawIndex
        omega0
      rw [tailRaw]
      change -rest.rawIndex + -edge.rawIndex = -(edge.rawIndex + rest.rawIndex)
      omega0

/-- Telescoping modulo-four phase formula along any open chain of clear edges. -/
def phaseFormula : {a b : Canonical} → (chain : ClearChain a b) →
    { turns : Int // chain.rawIndex = ClearEdge.pointQuarterPhase b - ClearEdge.pointQuarterPhase a + 4 * turns }
  | _, _, .nil _ => ⟨0, by change (0 : Int) = _ - _ + 4 * 0; ring1⟩
  | a, b, .cons edge hS rest =>
      let head := edge.phaseFormula
      let tail := rest.phaseFormula
      ⟨head.val + tail.val, by
        let hVal := head.val
        let tVal := tail.val
        have h1 : edge.rawIndex = ClearEdge.pointQuarterPhase edge.stopVal -
            ClearEdge.pointQuarterPhase edge.startVal + 4 * hVal := head.property
        have h2 : rest.rawIndex = ClearEdge.pointQuarterPhase b -
            ClearEdge.pointQuarterPhase edge.stopVal + 4 * tVal := tail.property
        change edge.rawIndex + rest.rawIndex =
          ClearEdge.pointQuarterPhase b - ClearEdge.pointQuarterPhase a + 4 * (hVal + tVal)
        rw [h1, h2, hS]
        ring1⟩

end ClearChain

set_option genInjectivity false in
/-- A closed loop of joined clear polynomial edges returning to its base value. -/
structure ClosedLoop where
  /-- Base Gaussian value at which the loop begins and closes. -/
  base : Canonical
  /-- Joined chain of clear polynomial edges starting and ending at `base`. -/
  chain : ClearChain base base

constructive_injectivity ClosedLoop

namespace ClosedLoop

/-- Raw doubled winding number of the closed loop (always divisible by 4). -/
@[expose] def rawWinding (loop : ClosedLoop) : Int :=
  loop.chain.rawIndex

/-- Independent integer winding number of the closed loop (`rawWinding / 4`). -/
@[expose] def winding (loop : ClosedLoop) : Int :=
  loop.rawWinding / 4

/-- Independent closed-loop divisibility law: `loop.rawWinding = 4 * loop.winding`. -/
theorem rawWinding_eq_four_mul_winding (loop : ClosedLoop) :
    loop.rawWinding = 4 * loop.winding := by
  let pf := loop.chain.phaseFormula
  have div4 : loop.rawWinding = 4 * pf.val := by
    have h := pf.property
    change loop.rawWinding = ClearEdge.pointQuarterPhase loop.base -
      ClearEdge.pointQuarterPhase loop.base + 4 * pf.val at h
    rw [h]
    ring1
  have qEq : loop.winding = pf.val := by
    unfold winding
    rw [div4]
    exact Data.Int.Division.mul_ediv_cancel_left pf.val (by decide : (4 : Int) ≠ 0)
  rw [qEq]
  exact div4

/-- Two closed loops with equal raw windings have equal integer windings. -/
theorem winding_eq_of_rawWinding_eq {first second : ClosedLoop}
    (rawEq : first.rawWinding = second.rawWinding) : first.winding = second.winding := by
  unfold winding
  rw [rawEq]

/-- Reverse a closed loop. -/
@[expose] def reverse (loop : ClosedLoop) : ClosedLoop :=
  ⟨loop.base, loop.chain.reverse⟩

/-- Reversing a closed loop negates its winding number. -/
theorem reverse_winding (loop : ClosedLoop) : loop.reverse.winding = -loop.winding := by
  apply Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [← loop.reverse.rawWinding_eq_four_mul_winding]
  change loop.chain.reverse.rawIndex = 4 * -loop.winding
  rw [loop.chain.rawIndex_reverse]
  change -loop.rawWinding = 4 * -loop.winding
  rw [loop.rawWinding_eq_four_mul_winding]
  ring1

end ClosedLoop

set_option genInjectivity false in
/-- Synchronized pair of open clear chains with matching parameter intervals and orientations. -/
inductive SyncChains : {a1 b1 a2 b2 : Canonical} → ClearChain a1 b1 → ClearChain a2 b2 → Type where
  /-- Two empty chains are synchronized. -/
  | nil (p1 p2 : Canonical) : SyncChains (.nil p1) (.nil p2)
  /-- Two edges on the same interval and orientation followed by synchronized tails. -/
  | cons {a1 b1 a2 b2 : Canonical} {e1 e2 : ClearEdge}
      {hS1 : e1.startVal = a1} {hS2 : e2.startVal = a2}
      {r1 : ClearChain e1.stopVal b1} {r2 : ClearChain e2.stopVal b2}
      (sameLower : e1.lower = e2.lower) (sameUpper : e1.upper = e2.upper)
      (sameDir : e1.forward = e2.forward)
      (tail : SyncChains r1 r2) :
      SyncChains (.cons e1 hS1 r1) (.cons e2 hS2 r2)

constructive_injectivity SyncChains

/-- Transport the start vertex of an open clear chain along a vertex equality. -/
@[expose] def ClearChain.transportStart {a a' b : Canonical} (eq : a = a') (ch : ClearChain a b) : ClearChain a' b :=
  eq ▸ ch

/-- Transporting the start vertex preserves the raw Cauchy index. -/
theorem ClearChain.rawIndex_transportStart {a a' b : Canonical} (eq : a = a') (ch : ClearChain a b) :
    (ClearChain.transportStart eq ch).rawIndex = ch.rawIndex := by
  cases eq; rfl

/-- Transporting the stop vertex preserves the raw Cauchy index. -/
theorem ClearChain.rawIndex_transportStop_eq {a b b' : Canonical} (eq : b = b') (ch : ClearChain a b) :
    (ClearChain.transportStop eq ch).rawIndex = ch.rawIndex := by
  cases eq; rfl

/-- Pointwise complex product of two synchronized open chains. -/
def SyncChains.product : {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    SyncChains c1 c2 → ClearChain (a1 * a2) (b1 * b2)
  | _, _, _, _, _, _, .nil p1 p2 => .nil (p1 * p2)
  | a1, _, a2, _, _, _, .cons (e1 := e1) (e2 := e2) (hS1 := hS1) (hS2 := hS2) sL sU sD tail =>
      let prodEdge := e1.mul e2 sL sU sD
      have startEq : prodEdge.startVal = a1 * a2 := by
        rw [← hS1, ← hS2]
        unfold prodEdge ClearEdge.mul ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
        dsimp only
        cases hDir : e1.forward with
        | true =>
            have d2 : e2.forward = true := sD.symm.trans hDir
            rw [d2, ite_eq_left rfl, ite_eq_left rfl, ← sL]
            apply Gaussian.Basic.ext
            · exact eval_productReal _ _ _ _ _
            · exact eval_productImag _ _ _ _ _
        | false =>
            have d2 : e2.forward = false := sD.symm.trans hDir
            rw [d2, ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true), ← sU]
            apply Gaussian.Basic.ext
            · exact eval_productReal _ _ _ _ _
            · exact eval_productImag _ _ _ _ _
      have stopEq : e1.stopVal * e2.stopVal = prodEdge.stopVal := by
        unfold prodEdge ClearEdge.mul ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
        dsimp only
        cases hDir : e1.forward with
        | true =>
            have d2 : e2.forward = true := sD.symm.trans hDir
            rw [d2, ite_eq_left rfl, ite_eq_left rfl, ← sU]
            apply Gaussian.Basic.ext
            · exact (eval_productReal _ _ _ _ _).symm
            · exact (eval_productImag _ _ _ _ _).symm
        | false =>
            have d2 : e2.forward = false := sD.symm.trans hDir
            rw [d2, ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true), ← sL]
            apply Gaussian.Basic.ext
            · exact (eval_productReal _ _ _ _ _).symm
            · exact (eval_productImag _ _ _ _ _).symm
      .cons prodEdge startEq (ClearChain.transportStart stopEq tail.product)

/-- Open-chain product formula with explicit telescoping endpoint corrections. -/
theorem SyncChains.product_rawIndex :
    {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    (sync : SyncChains c1 c2) →
    sync.product.rawIndex = c1.rawIndex + c2.rawIndex -
      ClearEdge.productVertexCorrection a1 a2 + ClearEdge.productVertexCorrection b1 b2
  | _, _, _, _, _, _, .nil p1 p2 => by
      unfold SyncChains.product ClearChain.rawIndex
      ring1
  | _, _, _, _, _, _, .cons (e1 := e1) (e2 := e2) (hS1 := hS1) (hS2 := hS2) sL sU sD tail => by
      have tailEq := tail.product_rawIndex
      have edgeEq := e1.mul_rawIndex e2 sL sU sD
      unfold SyncChains.product ClearChain.rawIndex
      rw [ClearChain.rawIndex_transportStart, edgeEq, tailEq, hS1, hS2]
      ring1

/-- Closed-loop product additivity: multiplying two synchronized closed loops adds their windings. -/
theorem ClosedLoop.product_winding {left right : ClosedLoop}
    (sync : SyncChains left.chain right.chain) :
    (ClosedLoop.mk (left.base * right.base) sync.product).winding = left.winding + right.winding := by
  apply Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [← (ClosedLoop.mk (left.base * right.base) sync.product).rawWinding_eq_four_mul_winding]
  change sync.product.rawIndex = 4 * (left.winding + right.winding)
  rw [sync.product_rawIndex, mul_add, ← left.rawWinding_eq_four_mul_winding,
    ← right.rawWinding_eq_four_mul_winding]
  change left.rawWinding + right.rawWinding - _ + _ = left.rawWinding + right.rawWinding
  ring1

/-- Pointwise positive-dot relation along a synchronized pair of open chains. -/
@[expose] def SyncChains.PositiveDot :
    {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    SyncChains c1 c2 → Prop
  | _, _, _, _, _, _, .nil _ _ => True
  | _, _, _, _, _, _, .cons (e1 := e1) (e2 := e2) _ _ _ tail =>
      (∀ t : Rational, e1.lower ≤ t ∧ t ≤ e1.upper →
        0 < e1.realPart.eval t * e2.realPart.eval t + e1.imagPart.eval t * e2.imagPart.eval t) ∧
      tail.PositiveDot

/-- Open-chain positive-dot comparison formula with telescoping vertex corrections. -/
theorem SyncChains.positiveDot_rawIndex :
    {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    (sync : SyncChains c1 c2) → sync.PositiveDot →
    c2.rawIndex = c1.rawIndex +
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 a1 a2 -
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 b1 b2
  | _, _, _, _, _, _, .nil _ _, _ => by
      change (0 : Int) = 0 + _ - _
      ring1
  | _, _, _, _, _, _, .cons (e1 := e1) (e2 := e2) (hS1 := hS1) (hS2 := hS2) sL sU sD tail, hPos => by
      obtain ⟨headPos, tailPos⟩ := hPos
      have edgeEq := e1.positiveDot_rawIndex e2 sL sU sD headPos
      have tailEq := tail.positiveDot_rawIndex tailPos
      change e2.rawIndex + _ = (e1.rawIndex + _) + _ - _
      rw [edgeEq, tailEq, hS1, hS2]
      ring1

/-- Closed-loop positive-dot homotopy invariance: pointwise positive dot product preserves integer winding. -/
theorem ClosedLoop.positiveDot_winding {source target : ClosedLoop}
    (sync : SyncChains source.chain target.chain) (pos : sync.PositiveDot) :
    target.winding = source.winding := by
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  have h := sync.positiveDot_rawIndex pos
  change target.rawWinding = source.rawWinding + _ - _ at h
  rw [h]
  ring1

/-- Pointwise evaluation equality along a synchronized pair of open chains preserves raw index. -/
@[expose] def SyncChains.EvalEq :
    {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    SyncChains c1 c2 → Prop
  | _, _, _, _, _, _, .nil _ _ => True
  | _, _, _, _, _, _, .cons (e1 := e1) (e2 := e2) _ _ _ tail =>
      (∀ t : Rational, e1.realPart.eval t = e2.realPart.eval t ∧ e1.imagPart.eval t = e2.imagPart.eval t) ∧
      tail.EvalEq

/-- Synchronized closed loops with pointwise equal coordinates have equal winding. -/
theorem ClosedLoop.evalEq_winding {first second : ClosedLoop}
    (sync : SyncChains first.chain second.chain) (eq : sync.EvalEq) :
    first.winding = second.winding := by
  have aux : ∀ {a1 b1 a2 b2 : Canonical} {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2}
      (s : SyncChains c1 c2), s.EvalEq → c1.rawIndex = c2.rawIndex := by
    intro a1 b1 a2 b2 c1 c2 s
    induction s with
    | nil _ _ => intro _; rfl
    | @cons _ _ _ _ e1 e2 _ _ _ _ sL sU sD tail ih =>
        intro ⟨hE, hT⟩
        have edgeEq : e1.rawIndex = e2.rawIndex := by
          unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
          rw [← sD, ← sL, ← sU]
          exact Basic.cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun t => (hE t).1) (fun t => (hE t).2)
        change e1.rawIndex + _ = e2.rawIndex + _
        rw [edgeEq, ih hT]
  exact ClosedLoop.winding_eq_of_rawWinding_eq (aux sync eq)

/-- Pointwise norm-dominance along a synchronized pair of open chains implies positive dot product. -/
@[expose] def SyncChains.NormDom :
    {a1 b1 a2 b2 : Canonical} → {c1 : ClearChain a1 b1} → {c2 : ClearChain a2 b2} →
    SyncChains c1 c2 → Prop
  | _, _, _, _, _, _, .nil _ _ => True
  | _, _, _, _, _, _, .cons (e1 := e1) (e2 := e2) _ _ _ tail =>
      (∀ t : Rational, e1.lower ≤ t ∧ t ≤ e1.upper → normSq (e2.evalAt t - e1.evalAt t) < normSq (e1.evalAt t)) ∧
      tail.NormDom

/-- Transport synchronized chains across start-vertex equalities. -/
@[expose] def SyncChains.castStart {a1 a1' b1 a2 a2' b2 : Canonical}
    (eq1 : a1 = a1') (eq2 : a2 = a2')
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2} (sync : SyncChains c1 c2) :
    SyncChains (ClearChain.transportStart eq1 c1) (ClearChain.transportStart eq2 c2) := by
  cases eq1; cases eq2; exact sync

/-- Transport synchronized chains across stop-vertex equalities. -/
@[expose] def SyncChains.castStop {a1 b1 b1' a2 b2 b2' : Canonical}
    (eq1 : b1 = b1') (eq2 : b2 = b2')
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2} (sync : SyncChains c1 c2) :
    SyncChains (ClearChain.transportStop eq1 c1) (ClearChain.transportStop eq2 c2) := by
  cases eq1; cases eq2; exact sync

/-- Start-vertex transport preserves `NormDom`. -/
theorem SyncChains.normDom_castStart {a1 a1' b1 a2 a2' b2 : Canonical}
    (eq1 : a1 = a1') (eq2 : a2 = a2')
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2} (sync : SyncChains c1 c2)
    (dom : sync.NormDom) : (SyncChains.castStart eq1 eq2 sync).NormDom := by
  cases eq1; cases eq2; exact dom

/-- Stop-vertex transport preserves `NormDom`. -/
theorem SyncChains.normDom_castStop {a1 b1 b1' a2 b2 b2' : Canonical}
    (eq1 : b1 = b1') (eq2 : b2 = b2')
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2} (sync : SyncChains c1 c2)
    (dom : sync.NormDom) : (SyncChains.castStop eq1 eq2 sync).NormDom := by
  cases eq1; cases eq2; exact dom

/-- Append two synchronized pairs of open clear chains. -/
@[expose] def SyncChains.append {a1 b1 c1 a2 b2 c2 : Canonical}
    {l1 : ClearChain a1 b1} {r1 : ClearChain b1 c1}
    {l2 : ClearChain a2 b2} {r2 : ClearChain b2 c2} :
    SyncChains l1 l2 → SyncChains r1 r2 → SyncChains (l1.append r1) (l2.append r2)
  | .nil _ _, sr => sr
  | .cons sL sU sD tail, sr => .cons sL sU sD (tail.append sr)

/-- Appending preserves `NormDom`. -/
theorem SyncChains.normDom_append {a1 b1 c1 a2 b2 c2 : Canonical}
    {l1 : ClearChain a1 b1} {r1 : ClearChain b1 c1}
    {l2 : ClearChain a2 b2} {r2 : ClearChain b2 c2}
    (sl : SyncChains l1 l2) (sr : SyncChains r1 r2)
    (hl : sl.NormDom) (hr : sr.NormDom) : (sl.append sr).NormDom := by
  induction sl with
  | nil _ _ => exact hr
  | cons _ _ _ _ ih => exact ⟨hl.1, ih sr hl.2 hr⟩

/-- Reverse a synchronized pair of open clear chains. -/
@[expose] def SyncChains.reverse {a1 b1 a2 b2 : Canonical}
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2} :
    SyncChains c1 c2 → SyncChains c1.reverse c2.reverse
  | .nil _ _ => .nil _ _
  | .cons (e1 := e1) (e2 := e2) (hS1 := hS1) (hS2 := hS2) sL sU sD tail =>
      tail.reverse.append
        (.cons sL sU (congrArg (!·) sD)
          (SyncChains.castStop (e1.reverse_stopVal.trans hS1) (e2.reverse_stopVal.trans hS2) (.nil _ _)))

/-- Reversing preserves `NormDom`. -/
theorem SyncChains.normDom_reverse {a1 b1 a2 b2 : Canonical}
    {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2}
    (sc : SyncChains c1 c2) (hDom : sc.NormDom) : sc.reverse.NormDom := by
  induction sc with
  | nil _ _ => exact True.intro
  | @cons _ _ _ _ e1 e2 hS1 hS2 _ _ sL sU sD tail ih =>
      apply SyncChains.normDom_append
      · exact ih hDom.2
      · exact ⟨hDom.1, SyncChains.normDom_castStop _ _ (.nil _ _) True.intro⟩

/-- Build a 4-edge closed rectangular loop from four consecutively joined clear edges. -/
@[expose] def ClosedLoop.rect4 (base : Canonical) (e1 e2 e3 e4 : ClearEdge)
    (h1 : e1.startVal = base) (h2 : e2.startVal = e1.stopVal)
    (h3 : e3.startVal = e2.stopVal) (h4 : e4.startVal = e3.stopVal)
    (h5 : e4.stopVal = base) : ClosedLoop :=
  ⟨base, .cons e1 h1 (.cons e2 h2 (.cons e3 h3 (.cons e4 h4 (ClearChain.transportStop h5 (.nil e4.stopVal)))))⟩

/-- Raw winding of a 4-edge rectangular loop is the sum of its four edge raw indices. -/
theorem ClosedLoop.rect4_rawWinding (base : Canonical) (e1 e2 e3 e4 : ClearEdge)
    (h1 : e1.startVal = base) (h2 : e2.startVal = e1.stopVal)
    (h3 : e3.startVal = e2.stopVal) (h4 : e4.startVal = e3.stopVal)
    (h5 : e4.stopVal = base) :
    (ClosedLoop.rect4 base e1 e2 e3 e4 h1 h2 h3 h4 h5).rawWinding =
      e1.rawIndex + e2.rawIndex + e3.rawIndex + e4.rawIndex := by
  change e1.rawIndex + (e2.rawIndex + (e3.rawIndex + (e4.rawIndex +
    (ClearChain.transportStop h5 (.nil e4.stopVal)).rawIndex))) = _
  rw [ClearChain.rawIndex_transportStop_eq]
  change e1.rawIndex + (e2.rawIndex + (e3.rawIndex + (e4.rawIndex + 0))) = _
  ring1

/-- Synchronize two 4-edge rectangular loops whose four pairs of edges share intervals and orientations. -/
@[expose] def SyncChains.rect4 {bA bB : Canonical}
    {a1 a2 a3 a4 c1 c2 c3 c4 : ClearEdge}
    {ha1 : a1.startVal = bA} {ha2 : a2.startVal = a1.stopVal}
    {ha3 : a3.startVal = a2.stopVal} {ha4 : a4.startVal = a3.stopVal} {ha5 : a4.stopVal = bA}
    {hc1 : c1.startVal = bB} {hc2 : c2.startVal = c1.stopVal}
    {hc3 : c3.startVal = c2.stopVal} {hc4 : c4.startVal = c3.stopVal} {hc5 : c4.stopVal = bB}
    (l1 : a1.lower = c1.lower) (u1 : a1.upper = c1.upper) (d1 : a1.forward = c1.forward)
    (l2 : a2.lower = c2.lower) (u2 : a2.upper = c2.upper) (d2 : a2.forward = c2.forward)
    (l3 : a3.lower = c3.lower) (u3 : a3.upper = c3.upper) (d3 : a3.forward = c3.forward)
    (l4 : a4.lower = c4.lower) (u4 : a4.upper = c4.upper) (d4 : a4.forward = c4.forward) :
    SyncChains
      (ClosedLoop.rect4 bA a1 a2 a3 a4 ha1 ha2 ha3 ha4 ha5).chain
      (ClosedLoop.rect4 bB c1 c2 c3 c4 hc1 hc2 hc3 hc4 hc5).chain :=
  .cons l1 u1 d1 (.cons l2 u2 d2 (.cons l3 u3 d3
    (.cons l4 u4 d4 (SyncChains.castStop ha5 hc5 (.nil a4.stopVal c4.stopVal)))))

/-- `NormDom` on a synchronized pair of 4-edge loops reduces to the four edge conditions. -/
theorem SyncChains.normDom_rect4 {bA bB : Canonical}
    {a1 a2 a3 a4 c1 c2 c3 c4 : ClearEdge}
    {ha1 : a1.startVal = bA} {ha2 : a2.startVal = a1.stopVal}
    {ha3 : a3.startVal = a2.stopVal} {ha4 : a4.startVal = a3.stopVal} {ha5 : a4.stopVal = bA}
    {hc1 : c1.startVal = bB} {hc2 : c2.startVal = c1.stopVal}
    {hc3 : c3.startVal = c2.stopVal} {hc4 : c4.startVal = c3.stopVal} {hc5 : c4.stopVal = bB}
    (l1 : a1.lower = c1.lower) (u1 : a1.upper = c1.upper) (d1 : a1.forward = c1.forward)
    (l2 : a2.lower = c2.lower) (u2 : a2.upper = c2.upper) (d2 : a2.forward = c2.forward)
    (l3 : a3.lower = c3.lower) (u3 : a3.upper = c3.upper) (d3 : a3.forward = c3.forward)
    (l4 : a4.lower = c4.lower) (u4 : a4.upper = c4.upper) (d4 : a4.forward = c4.forward)
    (h1 : ∀ t, a1.lower ≤ t ∧ t ≤ a1.upper → normSq (c1.evalAt t - a1.evalAt t) < normSq (a1.evalAt t))
    (h2 : ∀ t, a2.lower ≤ t ∧ t ≤ a2.upper → normSq (c2.evalAt t - a2.evalAt t) < normSq (a2.evalAt t))
    (h3 : ∀ t, a3.lower ≤ t ∧ t ≤ a3.upper → normSq (c3.evalAt t - a3.evalAt t) < normSq (a3.evalAt t))
    (h4 : ∀ t, a4.lower ≤ t ∧ t ≤ a4.upper → normSq (c4.evalAt t - a4.evalAt t) < normSq (a4.evalAt t)) :
    (SyncChains.rect4 (ha1 := ha1) (ha2 := ha2) (ha3 := ha3) (ha4 := ha4) (ha5 := ha5)
      (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) (hc4 := hc4) (hc5 := hc5)
      l1 u1 d1 l2 u2 d2 l3 u3 d3 l4 u4 d4).NormDom :=
  ⟨h1, h2, h3, h4, SyncChains.normDom_castStop ha5 hc5 (.nil a4.stopVal c4.stopVal) True.intro⟩

/-- `EvalEq` on a synchronized pair of 4-edge loops reduces to the four edge equalities. -/
theorem SyncChains.evalEq_rect4 {bA bB : Canonical}
    {a1 a2 a3 a4 c1 c2 c3 c4 : ClearEdge}
    {ha1 : a1.startVal = bA} {ha2 : a2.startVal = a1.stopVal}
    {ha3 : a3.startVal = a2.stopVal} {ha4 : a4.startVal = a3.stopVal} {ha5 : a4.stopVal = bA}
    {hc1 : c1.startVal = bB} {hc2 : c2.startVal = c1.stopVal}
    {hc3 : c3.startVal = c2.stopVal} {hc4 : c4.startVal = c3.stopVal} {hc5 : c4.stopVal = bB}
    (l1 : a1.lower = c1.lower) (u1 : a1.upper = c1.upper) (d1 : a1.forward = c1.forward)
    (l2 : a2.lower = c2.lower) (u2 : a2.upper = c2.upper) (d2 : a2.forward = c2.forward)
    (l3 : a3.lower = c3.lower) (u3 : a3.upper = c3.upper) (d3 : a3.forward = c3.forward)
    (l4 : a4.lower = c4.lower) (u4 : a4.upper = c4.upper) (d4 : a4.forward = c4.forward)
    (h1 : ∀ t, a1.realPart.eval t = c1.realPart.eval t ∧ a1.imagPart.eval t = c1.imagPart.eval t)
    (h2 : ∀ t, a2.realPart.eval t = c2.realPart.eval t ∧ a2.imagPart.eval t = c2.imagPart.eval t)
    (h3 : ∀ t, a3.realPart.eval t = c3.realPart.eval t ∧ a3.imagPart.eval t = c3.imagPart.eval t)
    (h4 : ∀ t, a4.realPart.eval t = c4.realPart.eval t ∧ a4.imagPart.eval t = c4.imagPart.eval t) :
    (SyncChains.rect4 (ha1 := ha1) (ha2 := ha2) (ha3 := ha3) (ha4 := ha4) (ha5 := ha5)
      (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) (hc4 := hc4) (hc5 := hc5)
      l1 u1 d1 l2 u2 d2 l3 u3 d3 l4 u4 d4).EvalEq := by
  have castNil : ∀ {x1 y1 x2 y2 : Canonical} (eq1 : x1 = y1) (eq2 : x2 = y2),
      (SyncChains.castStop eq1 eq2 (SyncChains.nil x1 x2)).EvalEq := by
    intro _ _ _ _ eq1 eq2; cases eq1; cases eq2; exact True.intro
  exact ⟨h1, h2, h3, h4, castNil ha5 hc5⟩

/-- Pointwise norm-dominance preserves closed-loop winding (constructive Rouché homotopy). -/
theorem ClosedLoop.normDom_winding {source target : ClosedLoop}
    (sync : SyncChains source.chain target.chain) (dom : sync.NormDom) :
    target.winding = source.winding := by
  have toPos : ∀ {a1 b1 a2 b2 : Canonical} {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2}
      (s : SyncChains c1 c2), s.NormDom → s.PositiveDot := by
    intro a1 b1 a2 b2 c1 c2 s
    induction s with
    | nil _ _ => intro _; exact True.intro
    | @cons _ _ _ _ e1 e2 _ _ _ _ _ _ _ tail ih =>
        intro ⟨hD, hT⟩
        exact ⟨fun t inside => ClearEdge.positiveDot_of_normSq_lt (hD t inside), ih hT⟩
  exact ClosedLoop.positiveDot_winding sync (toPos sync dom)

/-- Uniformly clear, uniformly Lipschitz 1-parameter deformation on `u ∈ [0, 1]` preserves closed-loop winding.

Computes an explicit finite step count `steps : Nat` from `floor > 0` and `lip ≥ 0` so every consecutive
step `u_k → u_{k+1}` satisfies pointwise norm-dominance, then telescopes across `k = 0 .. steps`. -/
theorem ClosedLoop.uniform_deformation_winding
    (family : Rational → ClosedLoop)
    (sync : ∀ u1 u2 : Rational, SyncChains (family u1).chain (family u2).chain)
    (floor lip : Rational) (floorPos : 0 < floor) (lipNonneg : 0 ≤ lip)
    (stepDom : ∀ u1 u2 : Rational, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
      lip * (u2 - u1) ^ 2 < floor → (sync u1 u2).NormDom) :
    (family 1).winding = (family 0).winding := by
  let ratio : Rational := lip / floor
  have ratioNonneg : 0 ≤ ratio := div_nonneg_direct lipNonneg floorPos.le
  let ceilN : Nat := Data.Rat.Rounding.Floor.ceilNat ratio
  let steps : Nat := ceilN + 1
  have stepsPos : 0 < steps := Nat.zero_lt_succ _
  have stepsRatPos : (0 : Rational) < (steps : Rational) :=
    Rat.Fraction.Cast.Order.natCast_pos_direct stepsPos
  have ratioLeSteps : ratio < (steps : Rational) := by
    have leCeil : ratio ≤ (ceilN : Rational) :=
      Data.Rat.Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNonneg
    have ltSucc : (ceilN : Rational) < (steps : Rational) :=
      Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _)
    exact leCeil.trans_lt ltSucc
  have stepsGe1 : (1 : Rational) ≤ (steps : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct stepsPos
  have stepsLeSq : (steps : Rational) ≤ (steps : Rational) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left_direct stepsGe1 stepsRatPos.le
    rw [mul_one, ← pow_two] at h
    exact h
  have stepBound : lip * ((1 : Rational) / (steps : Rational)) ^ 2 < floor := by
    have ratioLtSq : ratio < (steps : Rational) ^ 2 := ratioLeSteps.trans_le stepsLeSq
    have mulFloor := mul_lt_mul_of_pos_right_direct ratioLtSq floorPos
    have ratioCancel : ratio * floor = lip := by
      dsimp only [ratio]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
        Rat.Fraction.Field.inv_mul_cancel floor floorPos.ne.symm, mul_one]
    rw [ratioCancel] at mulFloor
    have invSqEq : ((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2 = 1 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul, pow_two, pow_two]
      calc
        ((steps : Rational)⁻¹ * (steps : Rational)⁻¹) * ((steps : Rational) * (steps : Rational)) =
            ((steps : Rational)⁻¹ * (steps : Rational)) * ((steps : Rational)⁻¹ * (steps : Rational)) := by ring1
        _ = 1 * 1 := by rw [Rat.Fraction.Field.inv_mul_cancel _ stepsRatPos.ne.symm]
        _ = 1 := one_mul 1
    have sqInvPos : 0 < ((1 : Rational) / (steps : Rational)) ^ 2 :=
      exact_rational_sq_pos (div_pos_direct (show (0 : Rational) < 1 by decide) stepsRatPos).ne.symm
    have scaled := mul_lt_mul_of_pos_right_direct mulFloor sqInvPos
    have rhsEq : (steps : Rational) ^ 2 * floor * ((1 : Rational) / (steps : Rational)) ^ 2 = floor := by
      calc
        (steps : Rational) ^ 2 * floor * ((1 : Rational) / (steps : Rational)) ^ 2 =
            (((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2) * floor := by ring1
        _ = 1 * floor := by rw [invSqEq]
        _ = floor := one_mul floor
    rw [rhsEq] at scaled
    exact scaled
  have gridEq : ∀ (k : Nat), k ≤ steps →
      (family ((k : Rational) / (steps : Rational))).winding = (family 0).winding := by
    intro k
    induction k with
    | zero =>
        intro _
        have zEq : ((0 : Nat) : Rational) / (steps : Rational) = 0 := by
          change (0 : Rational) / (steps : Rational) = 0
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, zero_mul]
        rw [zEq]
    | succ k ih =>
        intro hk
        have prevLe : k ≤ steps := Nat.le_of_succ_le hk
        have u1In : (0 : Rational) ≤ (k : Rational) / (steps : Rational) ∧
            (k : Rational) / (steps : Rational) ≤ 1 := by
          constructor
          · exact div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) stepsRatPos.le
          · have h := mul_le_mul_of_nonneg_right_direct
              (Rat.Fraction.Cast.Order.natCast_le_direct prevLe) (inv_pos_direct stepsRatPos).le
            rw [Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
            exact h
        have u2In : (0 : Rational) ≤ ((k + 1 : Nat) : Rational) / (steps : Rational) ∧
            ((k + 1 : Nat) : Rational) / (steps : Rational) ≤ 1 := by
          constructor
          · exact div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) stepsRatPos.le
          · have h := mul_le_mul_of_nonneg_right_direct
              (Rat.Fraction.Cast.Order.natCast_le_direct hk) (inv_pos_direct stepsRatPos).le
            rw [Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
            exact h
        have diffEq : ((k + 1 : Nat) : Rational) / (steps : Rational) -
            (k : Rational) / (steps : Rational) = (1 : Rational) / (steps : Rational) := by
          rw [Rat.Fraction.Cast.natCast_add_direct k 1, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          change ((k : Rational) + 1) * (steps : Rational)⁻¹ - (k : Rational) * (steps : Rational)⁻¹ =
            1 * (steps : Rational)⁻¹
          ring1
        have dom := stepDom ((k : Rational) / (steps : Rational))
          (((k + 1 : Nat) : Rational) / (steps : Rational)) u1In u2In (by rw [diffEq]; exact stepBound)
        exact (ClosedLoop.normDom_winding (sync _ _) dom).trans (ih prevLe)
  have oneEq : (steps : Rational) / (steps : Rational) = 1 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm]
  have final := gridEq steps (Nat.le_refl steps)
  rw [oneEq] at final
  exact final

end Purelib.Polynomial.Winding.Path
