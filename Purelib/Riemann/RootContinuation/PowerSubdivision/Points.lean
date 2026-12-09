module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.Endpoints
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Equivalence.Payment
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-!
# Paid anchored points on one retained move bridge

Each point stores its original bridge cache, accelerated program, residual
scale, normalized quotient and anchored product. The saved clock callback
compares adjacent points on the original dyadic word.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- One exact bridge point with its retained numerical and normalized programs.

The scale and quotient/product readbacks retain exactly the corresponding
point program, denominator, apartness and anchor values.
-/
@[expose] public def AnchoredPoint {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (time : Rational) (inside : InteriorStep.Inside time)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) :=
  (cache : InteriorStep.Cached bridge inputs time inside) ×
    (program : InteriorStep.Cached.Program cache) ×
      (_scale : {value : Rational //
        value = residualScale cache.polynomial.val cache.owner.val.box program.track}) ×
        (normalized : {value : CoherentNamed // value = CoherentNamed.div program.root.value denominator apart}) ×
          {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}

/-- Retain an already supplied actual point cache and program with their scalar and anchored reads. -/
public def AnchoredPoint.ofProgram {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {time : Rational} {inside : InteriorStep.Inside time}
    (cache : InteriorStep.Cached bridge inputs time inside) (program : InteriorStep.Cached.Program cache)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) :
    AnchoredPoint bridge inputs time inside denominator apart anchor :=
  let scale := residualScale cache.polynomial.val cache.owner.val.box program.track
  let normalized := CoherentNamed.div program.root.value denominator apart
  let product := CoherentNamed.mul anchor normalized
  ⟨cache, program, ⟨scale, rfl⟩, ⟨normalized, rfl⟩, ⟨product, rfl⟩⟩

/-- The anchored point retains the complete original supplied program value. -/
public theorem AnchoredPoint.ofProgram_rootValue {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {time : Rational} {inside : InteriorStep.Inside time}
    (cache : InteriorStep.Cached bridge inputs time inside) (program : InteriorStep.Cached.Program cache)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) :
    (AnchoredPoint.ofProgram cache program denominator apart anchor).2.1.root.value = program.root.value := (rfl)

/-- Compare one retained anchored point to a quotient and product of an equivalent root.

The common denominator, apartness and anchor enter both defining readbacks.
The comparison consumes the supplied quotient and product values.
-/
public def AnchoredPoint.product_equivalent_of_readbacks {left right : GaussianPolynomial}
    {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {time : Rational} {inside : InteriorStep.Inside time}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    (point : AnchoredPoint bridge inputs time inside denominator apart anchor)
    (numerator : CoherentNamed)
    (normalized : {value : CoherentNamed // value = CoherentNamed.div numerator denominator apart})
    (product : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val})
    (roots : Equivalence.NamedEquivalent point.2.1.root.value.name numerator.name) :
    Equivalence.NamedEquivalent point.2.2.2.2.val.name product.val.name := by
  let quotient := Name.Coherent.Division.Equivalence.coherentDiv_respects
    point.2.1.root.value numerator denominator denominator apart apart
    roots (Equivalence.NamedEquivalent.refl denominator.name)
  let quotientActual := quotient.transport
    (congrArg CoherentNamed.name point.2.2.2.1.property).symm
    (congrArg CoherentNamed.name normalized.property).symm
  let anchored := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    anchor anchor point.2.2.2.1.val normalized.val
    (Equivalence.NamedEquivalent.refl anchor.name) quotientActual
  exact anchored.transport (congrArg CoherentNamed.name point.2.2.2.2.property).symm
    (congrArg CoherentNamed.name product.property).symm

/-- Equivalent roots give equivalent retained anchored products across two actual bridge points.

The supplied points may belong to different bridges and different clocks.
Their shared denominator, apartness and anchor are retained unchanged. The
root relation is transported through the two stored quotient and product
readbacks, without rebuilding either actual program.
-/
public def AnchoredPoint.product_equivalent
    {firstLeft firstRight lastLeft lastRight : GaussianPolynomial}
    {firstBridge : OwnerBridge firstLeft firstRight} {lastBridge : OwnerBridge lastLeft lastRight}
    {firstInputs : InteriorStep.Inputs firstBridge} {lastInputs : InteriorStep.Inputs lastBridge}
    {firstTime lastTime : Rational} {firstInside : InteriorStep.Inside firstTime}
    {lastInside : InteriorStep.Inside lastTime}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    (first : AnchoredPoint firstBridge firstInputs firstTime firstInside denominator apart anchor)
    (last : AnchoredPoint lastBridge lastInputs lastTime lastInside denominator apart anchor)
    (roots : Equivalence.NamedEquivalent first.2.1.root.value.name last.2.1.root.value.name) :
    Equivalence.NamedEquivalent first.2.2.2.2.val.name last.2.2.2.2.val.name := by
  exact first.product_equivalent_of_readbacks last.2.1.root.value last.2.2.2.1 last.2.2.2.2 roots

/-- A paid comparison between two retained anchored products.

The result retains both actual product values, their relation, and the exact
comparison paid at the supplied observation starts and positive tolerance.
-/
@[expose] public def AnchoredProductPayment
    (sourceProduct targetProduct : CoherentNamed)
    (targetStart sourceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  (target : {value : CoherentNamed // value = targetProduct}) ×
    (source : {value : CoherentNamed // value = sourceProduct}) ×
      (relation : Equivalence.NamedEquivalent target.val.name source.val.name) ×
        {payment : Equivalence.Comparison (Name.Sampling.approximation target.val.name)
            (Name.Sampling.approximation source.val.name) targetStart sourceStart tolerance //
          payment = relation.compare targetStart sourceStart tolerance positive}

/-- Pay the original root handoff on the two supplied retained endpoint points.

Each point is supplied with its exact saved-program readback. The source root
relation is transported to those points and lifted through their common
normalization and anchor. The result retains the actual product owners, the
computed relation and its one requested payment.
-/
public def payAnchoredProgramHandoff
    {sourceLeft sourceRight targetLeft targetRight : GaussianPolynomial}
    {sourceBridge : OwnerBridge sourceLeft sourceRight} {targetBridge : OwnerBridge targetLeft targetRight}
    {sourceInputs : InteriorStep.Inputs sourceBridge} {targetInputs : InteriorStep.Inputs targetBridge}
    {sourceTime targetTime : Rational} {sourceInside : InteriorStep.Inside sourceTime}
    {targetInside : InteriorStep.Inside targetTime}
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (sourceCache : InteriorStep.Cached sourceBridge sourceInputs sourceTime sourceInside)
    (sourceProgram : InteriorStep.Cached.Program sourceCache)
    (sourcePoint : {value : AnchoredPoint sourceBridge sourceInputs sourceTime sourceInside denominator apart anchor //
      value = AnchoredPoint.ofProgram sourceCache sourceProgram denominator apart anchor})
    (targetCache : InteriorStep.Cached targetBridge targetInputs targetTime targetInside)
    (targetProgram : InteriorStep.Cached.Program targetCache)
    (targetPoint : {value : AnchoredPoint targetBridge targetInputs targetTime targetInside denominator apart anchor //
      value = AnchoredPoint.ofProgram targetCache targetProgram denominator apart anchor})
    (sourceTarget : Equivalence.NamedEquivalent sourceProgram.root.value.name targetProgram.root.value.name)
    (targetStart sourceStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    AnchoredProductPayment sourcePoint.val.2.2.2.2.val targetPoint.val.2.2.2.2.val
      targetStart sourceStart tolerance positive := by
  have sourceRead : sourcePoint.val.2.1.root.value = sourceProgram.root.value := by
    have read := congrArg (fun point : AnchoredPoint sourceBridge sourceInputs sourceTime sourceInside
      denominator apart anchor => point.2.1.root.value) sourcePoint.property
    exact read.trans (AnchoredPoint.ofProgram_rootValue sourceCache sourceProgram denominator apart anchor)
  have targetRead : targetPoint.val.2.1.root.value = targetProgram.root.value := by
    have read := congrArg (fun point : AnchoredPoint targetBridge targetInputs targetTime targetInside
      denominator apart anchor => point.2.1.root.value) targetPoint.property
    exact read.trans (AnchoredPoint.ofProgram_rootValue targetCache targetProgram denominator apart anchor)
  have sameRoots : Equivalence.NamedEquivalent targetPoint.val.2.1.root.value.name
      sourcePoint.val.2.1.root.value.name :=
    sourceTarget.symm.transport (congrArg CoherentNamed.name targetRead).symm
      (congrArg CoherentNamed.name sourceRead).symm
  let relation := AnchoredPoint.product_equivalent targetPoint.val sourcePoint.val sameRoots
  exact ⟨⟨targetPoint.val.2.2.2.2.val, rfl⟩, ⟨sourcePoint.val.2.2.2.2.val, rfl⟩,
    Equivalence.NamedEquivalent.pay relation targetStart sourceStart tolerance positive⟩


/-- Complete callable signature for a point built from the saved move packet. -/
@[expose] public def PrepareMovePoint : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Unit.Move.Path.Preparation.Prepared.Roots edge last.roots)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (packet : EdgeMoveEndpoints first last edge roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (clock : Subdivision.Endpoint),
    AnchoredPoint packet.actualBridge.val packet.actualInputs clock.parameter clock.inside denominator apart anchor

/-- Build one interior point using the packet's actual bridge, inputs and endpoint polynomials.

The two saved point readbacks supply literal coefficient values at both
bridge ends. The complete new cache and program are built once, then their
scale, quotient and product are retained beside them.
-/
public def prepareMovePoint : PrepareMovePoint := by
  intro source target degree degreeTwo small first last edge roots label leftStart rightStart packet
    denominator apart anchor clock
  let bridge := packet.actualBridge.val
  let inputs := packet.actualInputs
  let initial := packet.firstPoint
  let terminal := packet.lastPoint
  let sourceReading : {value : GaussianPolynomial // value = (Source source.unit degree degreeTwo).polynomial} :=
    ⟨initial.polynomial.val, initial.polynomial.property.trans bridge.connection.at_zero⟩
  let targetReading : {value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial} :=
    ⟨terminal.polynomial.val, terminal.polynomial.property.trans bridge.connection.at_one⟩
  let cache := InteriorStep.Cached.buildFromPolynomials bridge inputs sourceReading targetReading
    clock.parameter clock.inside
  let program := InteriorStep.Cached.Program.accelerate cache
  exact AnchoredPoint.ofProgram cache program denominator apart anchor

/-- Complete callable signature for applying the same retained clock payment to one original edge. -/
@[expose] public def CompareMovePoints : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots)
    (label : Fin degree.value) (leftStart rightStart : Nat)
    (packet : EdgeMoveEndpoints first last move roots label leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (initial : Nat)
    (clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
      denominator apart anchor requested initial)
    (segment : Subdivision.ParameterEdge)
    (_member : segment ∈ Subdivision.dyadicEdges clocks.2.1.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (left : AnchoredPoint packet.actualBridge.val packet.actualInputs segment.left.parameter segment.left.inside
      denominator apart anchor)
    (right : AnchoredPoint packet.actualBridge.val packet.actualInputs segment.right.parameter segment.right.inside
      denominator apart anchor)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat),
    (targetProduct : {value : CoherentNamed // value = right.2.2.2.2.val}) ×
      (sourceProduct : {value : CoherentNamed // value = left.2.2.2.2.val}) ×
        Equivalence.Comparison (Name.Sampling.approximation targetProduct.val.name)
          (Name.Sampling.approximation sourceProduct.val.name) targetStart sourceStart requested

/-- Compare adjacent cached point products using the original saved clock payment.

The same edge belongs to the paid stage's original dyadic word. Its two
supplied point programs and retained scale, quotient and product caches
pass unchanged to the original callback.
-/
public def compareMovePoints : CompareMovePoints := by
  intro source target degree degreeTwo small first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial clocks segment member left right
    rootTargetStart rootSourceStart targetStart sourceStart
  have ordered := (Subdivision.dyadicEdges_bounds clocks.2.1.stage
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
    (by decide) segment member).2.1
  have leftInside : segment.left.parameter ≤ segment.left.parameter ∧
      segment.left.parameter ≤ segment.right.parameter :=
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, ordered⟩
  have rightInside : segment.left.parameter ≤ segment.right.parameter ∧
      segment.right.parameter ≤ segment.right.parameter :=
    ⟨ordered, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩
  exact clocks.2.2 left.2.1 right.2.1 left.2.2.1 right.2.2.1
    left.2.2.2.1 right.2.2.2.1 left.2.2.2.2 right.2.2.2.2
    rootTargetStart rootSourceStart targetStart sourceStart (Nat.le_refl _) segment member leftInside rightInside

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
