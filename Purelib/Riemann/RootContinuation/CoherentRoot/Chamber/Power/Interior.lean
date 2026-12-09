module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
public import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Interior
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Interpolation
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap.Preparation
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Rational.Budget.Quotient
public import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Nat.Order
import Purelib.Data.Fin.Bijection.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap
import Purelib.RootIsolation.Owner.Bridge.Interpolation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Genuine pointwise root families on the original three-overlap unit-power path -/

public section

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.RootIsolation.Progressive.Power.Unit.Rebase
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_eval)
open Purelib.Geometry.Rational
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Budget
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.FTA.Squarefree (Input)

variable {source target : Canonical} (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
variable (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
variable (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)

/-- The exact original robust source frame of the unit-power move. -/
abbrev Source := Unit.Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo

/-- The original same-index transport overlap is the first occurrence of the path. -/
abbrev Move := Unit.Move.Overlap.unitMoveOverlap sourceUnit targetUnit degree degreeTwo small

/-- The original transported-to-isolated owner matching is the second occurrence of the path. -/
abbrev Rebase := Unit.Rebase.Overlap.unitRebaseOverlap sourceUnit targetUnit degree degreeTwo small

/-- The original isolation-to-robust owner rebase is the third occurrence of the path. -/
abbrev Robust := Unit.Frame.Overlap.isolationRobustOverlap
  (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo

/-- The actual matched index at the first intermediate original occurrence. -/
abbrev movedIndex (index : (Source sourceUnit degree degreeTwo).Index) :=
  (Move sourceUnit targetUnit degree degreeTwo small).matching.forward index

/-- The actual selected index at the second intermediate original occurrence. -/
abbrev selectedIndex (index : (Source sourceUnit degree degreeTwo).Index) :=
  (Rebase sourceUnit targetUnit degree degreeTwo small).matching.forward
    (movedIndex sourceUnit targetUnit degree degreeTwo small index)

set_option genInjectivity false in
/-- The three actual original selected bridge records, retained with their complete selector readbacks.

Each bridge belongs to its original overlap and bounded source occurrence.
Consumers use these cached values directly; the canonical selectors and their
underlying numerical refinements need not run again during family assembly.
-/
structure Bridges (index : (Source sourceUnit degree degreeTwo).Index) where
  /-- The retained original first same-index Rouché transport bridge. -/
  move : { value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
    value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index }
  /-- The retained original bridge to the independently selected target isolation owner. -/
  rebase : { value : OwnerBridge
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial //
    value = (Rebase sourceUnit targetUnit degree degreeTwo small).bridge
      (movedIndex sourceUnit targetUnit degree degreeTwo small index) }
  /-- The retained original bridge from that isolation occurrence to its robust target owner. -/
  robust : { value : OwnerBridge
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial
      (Unit.Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).polynomial //
    value = (Robust targetUnit degree degreeTwo).bridge
      (selectedIndex sourceUnit targetUnit degree degreeTwo small index) }

constructive_injectivity Bridges

namespace Bridges

/-- Read the exact ordered selected boxes from the three retained original bridges.

The whole-list certificate identifies the original path selectors at their
original bounded occurrences. Execution reads only these cached bridge fields.
-/
def boxes {index : (Source sourceUnit degree degreeTwo).Index}
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index) :
    { value : List Purelib.Geometry.Rational.Box //
      value = (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).bridgeBoxes index } :=
  ⟨[bridges.move.val.box, bridges.rebase.val.box, bridges.robust.val.box], by
    change [bridges.move.val.box, bridges.rebase.val.box, bridges.robust.val.box] =
      [((Move sourceUnit targetUnit degree degreeTwo small).bridge index).box,
       ((Rebase sourceUnit targetUnit degree degreeTwo small).bridge
         (movedIndex sourceUnit targetUnit degree degreeTwo small index)).box,
       ((Robust targetUnit degree degreeTwo).bridge
         (selectedIndex sourceUnit targetUnit degree degreeTwo small index)).box]
    rewrite [bridges.move.property, bridges.rebase.property, bridges.robust.property]
    rfl⟩

attribute [local irreducible] Purelib.Polynomial.Power.Gaussian.rootPolynomial in
set_option genInjectivity false in
/-- The actual source owner, complete matching and selected robust source used by the original three bridges.

The matching retains its actual assignment-radius state and selected bounded
occurrence. The last source uses that same occurrence, so the bridge cache
needs neither a second selector nor a canonical source refinement.
-/
structure Caches (index : (Source sourceUnit degree degreeTwo).Index) where
  /-- The exact saved original robust source owner. -/
  source : Owner.Local.Preparation.Prepared ((Source sourceUnit degree degreeTwo).owner index)
  /-- The exact complete original owner assignment, including its retained refinement. -/
  selection : Matching.Preparation.Selection sourceUnit targetUnit degree degreeTwo small
    (movedIndex sourceUnit targetUnit degree degreeTwo small index)
  /-- The saved original robust source at the actual selected target occurrence. -/
  targetSource : Power.Unit.Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit)
    targetUnit degree degreeTwo
    (Fin.cast (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
      (Matching.Preparation.selected selection))

constructive_injectivity Caches

/-- Build all three exact selected bridge records from their actual retained original parents. -/
def fromCaches {index : (Source sourceUnit degree degreeTwo).Index}
    (caches : Caches sourceUnit targetUnit degree degreeTwo small index) :
    Bridges sourceUnit targetUnit degree degreeTwo small index :=
  let first := Unit.Move.Overlap.Preparation.fromSource sourceUnit targetUnit degree degreeTwo small index caches.source
  let second := Preparation.fromSelection caches.selection
  let selected := Matching.Preparation.selected caches.selection
  let third := Unit.Frame.Overlap.Preparation.fromSource (nonzero_of_normSq_eq_one targetUnit)
    targetUnit degree degreeTwo selected caches.targetSource
  { move := first
    rebase := second
    robust := ⟨third.val, third.property.trans (congrArg
      (Unit.Frame.Overlap.isolationRobustBridge (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo)
      (Matching.Preparation.selected_eq caches.selection))⟩ }

/-- The move bridge consumes the actual saved source owner's box. -/
theorem fromCaches_move_box {index : (Source sourceUnit degree degreeTwo).Index}
    (caches : Caches sourceUnit targetUnit degree degreeTwo small index) :
    (fromCaches sourceUnit targetUnit degree degreeTwo small caches).move.val.box = caches.source.owner.box :=
  Unit.Move.Overlap.Preparation.fromSource_box sourceUnit targetUnit degree degreeTwo small index caches.source

/-- The rebase bridge consumes the matching's actual saved assignment-radius state. -/
theorem fromCaches_rebase_box {index : (Source sourceUnit degree degreeTwo).Index}
    (caches : Caches sourceUnit targetUnit degree degreeTwo small index) :
    (fromCaches sourceUnit targetUnit degree degreeTwo small caches).rebase.val.box =
      caches.selection.val.refined.box :=
  Preparation.fromSelection_box caches.selection

/-- The final bridge consumes the exact saved robust source at the selected target occurrence. -/
theorem fromCaches_robust_box {index : (Source sourceUnit degree degreeTwo).Index}
    (caches : Caches sourceUnit targetUnit degree degreeTwo small index) :
    (fromCaches sourceUnit targetUnit degree degreeTwo small caches).robust.val.box = caches.targetSource.val.box :=
  Unit.Frame.Overlap.Preparation.fromSource_box _ _ _ _ _ caches.targetSource

end Bridges

/-- The second original bridge reads the same target power polynomial at every rational parameter. -/
private theorem rebase_polynomialAt
    (index : (Source sourceUnit degree degreeTwo).Index) (time : Rational) :
    ((Rebase sourceUnit targetUnit degree degreeTwo small).bridge
      (movedIndex sourceUnit targetUnit degree degreeTwo small index)).connection.polynomialAt time =
      rootPolynomial target degree := by
  change (Unit.Rebase.Overlap.unitRebaseBridge sourceUnit targetUnit degree degreeTwo small _).connection.polynomialAt
    time = _
  unfold Unit.Rebase.Overlap.unitRebaseBridge
  rw [OwnerBridge.cast_polynomialAt]
  rfl

/-- The third original bridge reads the same target power polynomial at every rational parameter. -/
private theorem robust_polynomialAt
    (index : (Source sourceUnit degree degreeTwo).Index) (time : Rational) :
    ((Robust targetUnit degree degreeTwo).bridge
      (selectedIndex sourceUnit targetUnit degree degreeTwo small index)).connection.polynomialAt time =
      rootPolynomial target degree := by
  change (Unit.Frame.Overlap.isolationRobustBridge (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo
    _).connection.polynomialAt time = _
  unfold Unit.Frame.Overlap.isolationRobustBridge
  rw [OwnerBridge.cast_polynomialAt]
  rfl

/-- Genuine regularity inputs consume the actual first bridge's complete coefficient readback. -/
private def moveInputs {index : (Source sourceUnit degree degreeTwo).Index}
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index) : InteriorStep.Inputs bridges.move.val := by
  intro time inside
  rw [bridges.move.property]
  exact Unit.Move.Interpolation.unitMoveBridge_input sourceUnit targetUnit degree degreeTwo small index time inside

/-- Genuine regularity inputs consume the actual same-polynomial second bridge. -/
private def rebaseInputs {index : (Source sourceUnit degree degreeTwo).Index}
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index) :
    InteriorStep.Inputs bridges.rebase.val := by
  intro time _
  rw [bridges.rebase.property, rebase_polynomialAt]
  exact Power.Isolation.isolationInput (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo

/-- Genuine regularity inputs consume the actual same-polynomial third bridge. -/
private def robustInputs {index : (Source sourceUnit degree degreeTwo).Index}
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index) :
    InteriorStep.Inputs bridges.robust.val := by
  intro time _
  rw [bridges.robust.property, robust_polynomialAt]
  exact Power.Isolation.isolationInput (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo

/-- Assemble genuine all-rational-parameter families on the exact supplied original three-overlap trace.

Every original source, intermediate and endpoint cache remains in its original
cons. Each selected cached bridge supplies its own actual pointwise owner,
track and certified root, including the constant-polynomial rebases. Retained
handoffs compute endpoint relations and reuse their original point caches.
-/
def ofTrace {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index) : Trace.Interior trace :=
  let sourcePolynomial := rootPolynomial source degree
  let targetPolynomial := rootPolynomial target degree
  let sourceReading : { value : GaussianPolynomial // value = (Source sourceUnit degree degreeTwo).polynomial } :=
    ⟨sourcePolynomial, (Unit.Frame.robustChamberFrame_polynomial
      (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).symm⟩
  let movedReading : { value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial } :=
    ⟨targetPolynomial, (Unit.Move.Frame.unitTransportedFrame_polynomial
      sourceUnit targetUnit degree degreeTwo small).symm⟩
  let selectedReading : { value : GaussianPolynomial // value =
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial } :=
    ⟨targetPolynomial, (Frame.Basic.chamberFrame_polynomial
      (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).symm⟩
  let robustReading : { value : GaussianPolynomial // value =
      (Unit.Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).polynomial } :=
    ⟨targetPolynomial, (Unit.Frame.robustChamberFrame_polynomial
      (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).symm⟩
  Trace.Interior.prepareCons trace fun moved rest =>
    let firstInputs := moveInputs sourceUnit targetUnit degree degreeTwo small bridges
    let first := InteriorStep.Handoffs.ofCaches original moved bridges.move firstInputs
      (fun time inside => InteriorStep.Cached.buildFromPolynomials bridges.move.val firstInputs
        sourceReading movedReading time inside)
    ⟨first.interior, Trace.Interior.prepareCons rest fun selected rest =>
      let secondInputs := rebaseInputs sourceUnit targetUnit degree degreeTwo small bridges
      let second := InteriorStep.Handoffs.ofCaches moved selected bridges.rebase secondInputs
        (fun time inside => InteriorStep.Cached.buildFromPolynomials bridges.rebase.val secondInputs
          movedReading selectedReading time inside)
      ⟨second.interior, Trace.Interior.prepareCons rest fun robust rest =>
        let thirdInputs := robustInputs sourceUnit targetUnit degree degreeTwo small bridges
        let third := InteriorStep.Handoffs.ofCaches selected robust bridges.robust thirdInputs
          (fun time inside => InteriorStep.Cached.buildFromPolynomials bridges.robust.val thirdInputs
            selectedReading robustReading time inside)
        ⟨third.interior, Trace.Interior.prepareNil rest⟩⟩⟩

set_option genInjectivity false in
/-- A retained original trace, bridge parents and genuine all-parameter interior construction.

Both the cached bridge computation and the actual interior family carry their
whole original defining equations. Retaining the input caches keeps the full
matching refinement and robust source beside their derived bridge records.
-/
structure Prepared {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original) where
  /-- The exact original complete numerical trace is physically retained. -/
  original : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original
  /-- The retained trace is this same original parent. -/
  original_eq : original = trace
  /-- The actual saved parents of all three selected bridge records. -/
  caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index
  /-- The actual once-computed original selected bridge records. -/
  bridges : Bridges sourceUnit targetUnit degree degreeTwo small index
  /-- The bridges consume those same complete retained parents. -/
  bridges_eq : bridges = Bridges.fromCaches sourceUnit targetUnit degree degreeTwo small caches
  /-- The genuine point family and same-parameter handoffs on the retained original trace. -/
  interior : Trace.Interior original
  /-- The family is the actual original finite assembly on the retained bridges. -/
  computed : interior = ofTrace sourceUnit targetUnit degree degreeTwo small original bridges

constructive_injectivity Prepared

/-- Attach the actual once-built original bridge records and their retained source caches to the same trace. -/
def prepareWithBridges {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index)
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index)
    (computed : bridges = Bridges.fromCaches sourceUnit targetUnit degree degreeTwo small caches) :
    Prepared sourceUnit targetUnit degree degreeTwo small trace :=
  let interior := ofTrace sourceUnit targetUnit degree degreeTwo small trace bridges
  ⟨trace, rfl, caches, bridges, computed, interior, rfl⟩

/-- Attach cached original bridges and genuine interior families to the same actual numerical trace. -/
def prepare {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index) :
    Prepared sourceUnit targetUnit degree degreeTwo small trace :=
  let bridges := Bridges.fromCaches sourceUnit targetUnit degree degreeTwo small caches
  prepareWithBridges sourceUnit targetUnit degree degreeTwo small trace caches bridges rfl

/-- Consuming exact supplied original bridges preserves the complete original attachment result. -/
theorem prepareWithBridges_eq {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index)
    (bridges : Bridges sourceUnit targetUnit degree degreeTwo small index)
    (computed : bridges = Bridges.fromCaches sourceUnit targetUnit degree degreeTwo small caches) :
    prepareWithBridges sourceUnit targetUnit degree degreeTwo small trace caches bridges computed =
      prepare sourceUnit targetUnit degree degreeTwo small trace caches := by
  cases computed
  rfl

/-- Attachment physically retains the actual complete original bridge parents. -/
private theorem prepare_caches_readback {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index) :
    (prepare sourceUnit targetUnit degree degreeTwo small trace caches).caches = caches := rfl

/-- Read the complete unchanged bridge parents from the actual retained attachment. -/
theorem prepare_caches {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (trace : Trace (Unit.Move.Path.unitSmallMovePath sourceUnit targetUnit degree degreeTwo small) index original)
    (caches : Bridges.Caches sourceUnit targetUnit degree degreeTwo small index) :
    (prepare sourceUnit targetUnit degree degreeTwo small trace caches).caches = caches :=
  prepare_caches_readback sourceUnit targetUnit degree degreeTwo small trace caches

/-- Reindex a retained elimination cache to an equal constant coefficient reading. -/
private def constantElimination {polynomial actual : GaussianPolynomial} (same : actual = polynomial)
    (input : Input polynomial) (elimination : Input.Elimination input) :
    Input.Elimination (same.symm ▸ input) := by
  cases same
  exact elimination

/-- Prepare all six actual endpoint programs before protection on the assignment-based three-overlap trace.

The first bridge retains the original coefficient move and its time-dependent
regularity input. The two rebases retain their actual supplied states and the
same cached target input on a constant polynomial. Every point and both
endpoint handoffs use the existing complete root-cache construction; no old
bridge or path equality is asserted for the new middle occurrence.
-/
def withAssignmentPrograms {Result : Sort u} {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Unit.Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index))
    (trace : Trace (Unit.Move.Path.Preparation.fromAssignment sourceUnit targetUnit degree degreeTwo small index
      targetFrame assignment) index original)
    (sourceOwner : Owner.Local.Preparation.Prepared ((Source sourceUnit degree degreeTwo).owner index))
    (targetSource : Power.Unit.Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit)
      targetUnit degree degreeTwo
      (Fin.cast (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
        assignment.selected))
    (prepare : (occurrence : Fin 3) → (endpoint : Fin 2) →
      {left right : GaussianPolynomial} → {bridge : OwnerBridge left right} → {inputs : InteriorStep.Inputs bridge} →
      {time : Rational} → {inside : InteriorStep.Inside time} →
      (cached : InteriorStep.Cached bridge inputs time inside) →
      (InteriorStep.Cached.Program cached → Result) → Result)
    (use : Trace.Interior trace → Result) : Result := by
  rcases targetFrame with ⟨frame, isolation, input, certificate, ⟨frameEq, isolationEq, inputEq, certificateEq⟩⟩
  let elimination := Input.Elimination.ofCertificate input certificate certificateEq
  cases frameEq
  let firstBridge := Unit.Move.Overlap.Preparation.fromSource sourceUnit targetUnit degree degreeTwo small
    index sourceOwner
  let actualRebase := Preparation.overlapFromAssignment assignment
  have movedEq : movedIndex sourceUnit targetUnit degree degreeTwo small index =
      Fin.cast (Unit.Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index :=
    Purelib.Data.Fin.Bijection.cast_forward _ index
  have selectedEq : actualRebase.matching.forward (movedIndex sourceUnit targetUnit degree degreeTwo small index) =
      assignment.selected :=
    (congrArg actualRebase.matching.forward movedEq).trans
      (Preparation.overlapFromAssignment_forward assignment)
  let secondBridge : { value : OwnerBridge
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial //
    value = actualRebase.bridge (movedIndex sourceUnit targetUnit degree degreeTwo small index) } :=
    ⟨Preparation.fromAssignment assignment,
      (Preparation.overlapFromAssignment_bridge assignment).symm.trans
        (congrArg actualRebase.bridge movedEq.symm)⟩
  let robustBridge := Unit.Frame.Overlap.Preparation.fromSource (nonzero_of_normSq_eq_one targetUnit)
    targetUnit degree degreeTwo assignment.selected targetSource
  let thirdBridge : { value : OwnerBridge
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial
      (Unit.Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).polynomial //
    value = (Robust targetUnit degree degreeTwo).bridge
      (actualRebase.matching.forward (movedIndex sourceUnit targetUnit degree degreeTwo small index)) } :=
    ⟨robustBridge.val, robustBridge.property.trans
      (congrArg (Unit.Frame.Overlap.isolationRobustBridge (nonzero_of_normSq_eq_one targetUnit)
        targetUnit degree degreeTwo) selectedEq.symm)⟩
  let firstInputs : InteriorStep.Inputs firstBridge.val := by
    intro time inside
    rewrite [firstBridge.property]
    exact Unit.Move.Interpolation.unitMoveBridge_input sourceUnit targetUnit degree degreeTwo small index time inside
  let secondInputs : InteriorStep.Inputs secondBridge.val := fun time _ =>
    (Preparation.fromAssignment_polynomialAt assignment time).symm ▸ input
  let thirdInputs : InteriorStep.Inputs thirdBridge.val := fun time _ =>
    (Unit.Frame.Overlap.Preparation.fromSource_polynomialAt (nonzero_of_normSq_eq_one targetUnit)
      targetUnit degree degreeTwo assignment.selected targetSource time).symm ▸ input
  let sourcePolynomial := rootPolynomial source degree
  let targetPolynomial := rootPolynomial target degree
  let sourceReading : { value : GaussianPolynomial // value = (Source sourceUnit degree degreeTwo).polynomial } :=
    ⟨sourcePolynomial, (Unit.Frame.robustChamberFrame_polynomial
      (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).symm⟩
  let movedReading : { value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial } :=
    ⟨targetPolynomial, (Unit.Move.Frame.unitTransportedFrame_polynomial
      sourceUnit targetUnit degree degreeTwo small).symm⟩
  let selectedReading : { value : GaussianPolynomial // value =
      (Frame.Basic.chamberFrame (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).polynomial } :=
    ⟨targetPolynomial, (Frame.Basic.chamberFrame_polynomial
      (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).symm⟩
  let robustReading : { value : GaussianPolynomial // value =
      (Unit.Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).polynomial } :=
    ⟨targetPolynomial, (Unit.Frame.robustChamberFrame_polynomial
      (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo).symm⟩
  exact Trace.Interior.withCons trace fun moved rest firstCons =>
    Trace.Interior.withCons rest fun selected rest secondCons =>
      Trace.Interior.withCons rest fun robust rest thirdCons =>
        let firstCaches := fun time inside => InteriorStep.Cached.buildFromPolynomials firstBridge.val firstInputs
          sourceReading movedReading time inside
        let secondCaches := fun time inside =>
          InteriorStep.Cached.buildFromPolynomialsWithElimination secondBridge.val secondInputs
            movedReading selectedReading time inside ⟨secondInputs time inside, rfl⟩
            (constantElimination
              (Preparation.fromAssignment_polynomialAt assignment time)
              input elimination)
        let thirdCaches := fun time inside =>
          InteriorStep.Cached.buildFromPolynomialsWithElimination thirdBridge.val thirdInputs
            selectedReading robustReading time inside ⟨thirdInputs time inside, rfl⟩
            (constantElimination
              (Unit.Frame.Overlap.Preparation.fromSource_polynomialAt (nonzero_of_normSq_eq_one targetUnit)
                targetUnit degree degreeTwo assignment.selected targetSource time)
              input elimination)
        let firstInitial := firstCaches 0 InteriorStep.zero_inside
        let firstTerminal := firstCaches 1 InteriorStep.one_inside
        let secondInitial := secondCaches 0 InteriorStep.zero_inside
        let secondTerminal := secondCaches 1 InteriorStep.one_inside
        let thirdInitial := thirdCaches 0 InteriorStep.zero_inside
        let thirdTerminal := thirdCaches 1 InteriorStep.one_inside
        prepare ⟨0, by decide⟩ ⟨0, by decide⟩ firstInitial fun firstInitialProgram =>
          prepare ⟨0, by decide⟩ ⟨1, by decide⟩ firstTerminal fun firstTerminalProgram =>
            prepare ⟨1, by decide⟩ ⟨0, by decide⟩ secondInitial fun secondInitialProgram =>
              prepare ⟨1, by decide⟩ ⟨1, by decide⟩ secondTerminal fun secondTerminalProgram =>
                prepare ⟨2, by decide⟩ ⟨0, by decide⟩ thirdInitial fun thirdInitialProgram =>
                  prepare ⟨2, by decide⟩ ⟨1, by decide⟩ thirdTerminal fun thirdTerminalProgram =>
                    let first := InteriorStep.Handoffs.ofEndpoints original moved firstBridge firstInputs firstCaches
                      ⟨firstInitial, rfl⟩ ⟨firstTerminal, rfl⟩ firstInitialProgram firstTerminalProgram
                      (fun _ _ cached => InteriorStep.Cached.Program.accelerate cached)
                    let second := InteriorStep.Handoffs.ofEndpoints moved selected secondBridge secondInputs
                      secondCaches
                      ⟨secondInitial, rfl⟩ ⟨secondTerminal, rfl⟩ secondInitialProgram secondTerminalProgram
                      (fun _ _ cached => InteriorStep.Cached.Program.accelerate cached)
                    let third := InteriorStep.Handoffs.ofEndpoints selected robust thirdBridge thirdInputs thirdCaches
                      ⟨thirdInitial, rfl⟩ ⟨thirdTerminal, rfl⟩ thirdInitialProgram thirdTerminalProgram
                      (fun _ _ cached => InteriorStep.Cached.Program.accelerate cached)
                    use (firstCons first.interior (secondCons second.interior
                      (thirdCons third.interior (Trace.Interior.prepareNil rest))))

/-- Assemble pure dyadic endpoint programs on the same actual three-overlap assignment trace.

Each actual parent and endpoint program is retained once. All six programs
are prepared before protection; arbitrary other rational parameters keep the
same pure dyadic construction.
-/
def fromAssignment {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Unit.Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index))
    (trace : Trace (Unit.Move.Path.Preparation.fromAssignment sourceUnit targetUnit degree degreeTwo small index
      targetFrame assignment) index original)
    (sourceOwner : Owner.Local.Preparation.Prepared ((Source sourceUnit degree degreeTwo).owner index))
    (targetSource : Power.Unit.Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit)
      targetUnit degree degreeTwo
      (Fin.cast (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
        assignment.selected)) : Trace.Interior trace :=
  withAssignmentPrograms sourceUnit targetUnit degree degreeTwo small targetFrame assignment trace
    sourceOwner targetSource
    (fun _ _ {_ _ _ _ _ _} cached use => use (InteriorStep.Cached.Program.accelerate cached))
    (fun result => result)

/-- Actual assignment-family assembly retains the complete supplied numerical trace. -/
theorem fromAssignment_original {index : (Source sourceUnit degree degreeTwo).Index}
    {original : Root (Source sourceUnit degree degreeTwo) index}
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Unit.Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index))
    (trace : Trace (Unit.Move.Path.Preparation.fromAssignment sourceUnit targetUnit degree degreeTwo small index
      targetFrame assignment) index original)
    (sourceOwner : Owner.Local.Preparation.Prepared ((Source sourceUnit degree degreeTwo).owner index))
    (targetSource : Power.Unit.Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit)
      targetUnit degree degreeTwo
      (Fin.cast (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
        assignment.selected)) :
    (fromAssignment sourceUnit targetUnit degree degreeTwo small targetFrame assignment trace
      sourceOwner targetSource).original = trace :=
  Trace.Interior.original_eq _

/-- A retained interior numerical program pays its own power residual after the exact polynomial readback. -/
private theorem program_power_residual_le
    {left right : GaussianPolynomial} {bridge : OwnerBridge left right}
    {inputs : InteriorStep.Inputs bridge} {time : Rational} {inside : InteriorStep.Inside time}
    {cached : InteriorStep.Cached bridge inputs time inside}
    (program : InteriorStep.Cached.Program cached) (parameter : Canonical) (degree : RootDegree)
    (polynomialRead : cached.polynomial.val = rootPolynomial parameter degree) (stage : Nat) :
    normSq (program.root.approximation.sample stage ^ degree.value - parameter) ≤
      quarterRadius (residualScale cached.polynomial.val cached.owner.val.box program.track) stage := by
  let sample := program.root.approximation.sample stage
  let error := quarterRadius (residualScale cached.polynomial.val cached.owner.val.box program.track) stage
  have retained : normSq (cached.polynomial.val.eval sample) ≤ error :=
    Eq.mpr (congrArg (fun approximation : Approximation =>
      normSq (cached.polynomial.val.eval (approximation.sample stage)) ≤ error)
        program.root.approximation_eq) (program.root.residual stage)
  have evaluationRead : cached.polynomial.val.eval sample = sample ^ degree.value - parameter :=
    (congrArg (fun polynomial : GaussianPolynomial => polynomial.eval sample) polynomialRead).trans
      (rootPolynomial_eval parameter sample degree)
  exact (congrArg normSq evaluationRead).symm.trans_le retained

/-- Two actual interior programs on the same original unit-move bridge obey its finite displacement bound.

Each program keeps its original point cache, numerical track and residual
scale. Independent observation clocks use the same original source robust
box; neither point program nor endpoint owner is reconstructed.
-/
theorem programs_displacement_le
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val}
    {firstClock lastClock : Rational}
    {firstClockInside : InteriorStep.Inside firstClock} {lastClockInside : InteriorStep.Inside lastClock}
    {firstCache : InteriorStep.Cached bridge.val inputs firstClock firstClockInside}
    {lastCache : InteriorStep.Cached bridge.val inputs lastClock lastClockInside}
    (firstProgram : InteriorStep.Cached.Program firstCache)
    (lastProgram : InteriorStep.Cached.Program lastCache) (firstStage lastStage : Nat) :
    normSq (lastProgram.root.approximation.sample lastStage -
      firstProgram.root.approximation.sample firstStage) ≤
      128 * (normSq
        (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) +
        quarterRadius (residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track) lastStage +
        quarterRadius (residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track)
          firstStage) := by
  let firstPoint := firstProgram.root.approximation.sample firstStage
  let lastPoint := lastProgram.root.approximation.sample lastStage
  let firstParameter := Affine.line source (target - source) firstClock
  let lastParameter := Affine.line source (target - source) lastClock
  let firstError :=
    quarterRadius (residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track) firstStage
  let lastError :=
    quarterRadius (residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track) lastStage
  let rootIndex := Fin.cast
    (Unit.Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo) index
  have bridgeBox : bridge.val.box =
      Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo rootIndex :=
    (congrArg (fun actual => actual.box) bridge.property).trans
      ((Unit.Move.Overlap.unitMoveBridge_box sourceUnit targetUnit degree degreeTwo small index).trans
        (Unit.Frame.robustChamberFrame_owner_box
          (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo index))
  have firstContained :
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo rootIndex).Contains firstPoint :=
    Eq.mp (congrArg (fun box : Box => box.Contains firstPoint) bridgeBox)
      (firstProgram.sample_inside firstStage)
  have lastContained :
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree degreeTwo rootIndex).Contains lastPoint :=
    Eq.mp (congrArg (fun box : Box => box.Contains lastPoint) bridgeBox)
      (lastProgram.sample_inside lastStage)
  have polynomialAt (time : Rational) : bridge.val.connection.polynomialAt time =
      rootPolynomial (Affine.line source (target - source) time) degree :=
    (congrArg (fun actual => actual.connection.polynomialAt time) bridge.property).trans
      (Unit.Move.Interpolation.unitMoveBridge_polynomialAt sourceUnit targetUnit degree degreeTwo small index time)
  have firstPolynomial : firstCache.polynomial.val = rootPolynomial firstParameter degree :=
    firstCache.polynomial.property.trans (polynomialAt firstClock)
  have lastPolynomial : lastCache.polynomial.val = rootPolynomial lastParameter degree :=
    lastCache.polynomial.property.trans (polynomialAt lastClock)
  have firstResidual : normSq (firstPoint ^ degree.value - firstParameter) ≤ firstError :=
    program_power_residual_le firstProgram firstParameter degree firstPolynomial firstStage
  have lastResidual : normSq (lastPoint ^ degree.value - lastParameter) ≤ lastError :=
    program_power_residual_le lastProgram lastParameter degree lastPolynomial lastStage
  exact Power.Unit.Box.Residual.normSq_sub_le_radicand_and_residuals
    (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo rootIndex
    lastContained firstContained lastResidual firstResidual

/-- Compare two supplied interior programs after paying their actual residual scales.

Both complete numerical programs remain the returned original values. The
supplied scalar caches retain their exact original-track readbacks; runtime
payment reads only those saved scalars. The comparison preserves the requested
target/source starts independently and retains the original chord displacement alongside its positive paid residual
allowance; no root, cache, track or geometric output is constructed again.
-/
def programs_displacement_comparison
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val}
    {firstClock lastClock : Rational}
    {firstClockInside : InteriorStep.Inside firstClock} {lastClockInside : InteriorStep.Inside lastClock}
    {firstCache : InteriorStep.Cached bridge.val inputs firstClock firstClockInside}
    {lastCache : InteriorStep.Cached bridge.val inputs lastClock lastClockInside}
    (firstProgram : InteriorStep.Cached.Program firstCache)
    (lastProgram : InteriorStep.Cached.Program lastCache)
    (firstScale : {value : Rational //
      value = residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track})
    (lastScale : {value : Rational //
      value = residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track})
    (targetStart sourceStart : Nat) {epsilon : Rational} (positive : 0 < epsilon) :
    (targetProgram : {value : InteriorStep.Cached.Program lastCache // value = lastProgram}) ×
      (sourceProgram : {value : InteriorStep.Cached.Program firstCache // value = firstProgram}) ×
        Equivalence.Comparison targetProgram.val.root.approximation sourceProgram.val.root.approximation
          targetStart sourceStart
          (128 * normSq
            (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) +
              epsilon) := by
  let targetScale := lastScale.val
  let sourceScale := firstScale.val
  have targetNonnegative : 0 ≤ targetScale :=
    Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) lastScale.property)
      (residualScale_nonneg _ _ lastProgram.track)
  have sourceNonnegative : 0 ≤ sourceScale :=
    Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) firstScale.property)
      (residualScale_nonneg _ _ firstProgram.track)
  have displacement (targetStage sourceStage : Nat) :
      normSq (lastProgram.root.approximation.sample targetStage -
        firstProgram.root.approximation.sample sourceStage) ≤
        128 * (normSq
          (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) +
          quarterRadius targetScale targetStage + quarterRadius sourceScale sourceStage) :=
    Eq.mpr (congrArg₂ (fun targetCoefficient sourceCoefficient : Rational =>
      normSq (lastProgram.root.approximation.sample targetStage -
        firstProgram.root.approximation.sample sourceStage) ≤
        128 * (normSq
          (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) +
          quarterRadius targetCoefficient targetStage + quarterRadius sourceCoefficient sourceStage))
      lastScale.property firstScale.property)
      (programs_displacement_le sourceUnit targetUnit degree degreeTwo small
        index bridge firstProgram lastProgram sourceStage targetStage)
  let floor := Equivalence.Comparison.quarterMovementFloor lastProgram.root.approximation
    firstProgram.root.approximation
    targetScale sourceScale 128
    (normSq (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock))
    targetNonnegative sourceNonnegative
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 128) (Nat.zero_le 128))
    displacement
    (max targetStart sourceStart) positive
  let compared : Equivalence.Comparison lastProgram.root.approximation firstProgram.root.approximation
      targetStart sourceStart
      (128 * normSq
        (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) + epsilon) :=
    ⟨floor.val, floor.val, Nat.le_trans (Data.Nat.Order.le_max_left _ _) floor.property.1,
      Nat.le_trans (Data.Nat.Order.le_max_right _ _) floor.property.1,
      fun targetLater sourceLater => floor.property.2 _ _ targetLater sourceLater⟩
  exact ⟨⟨lastProgram, rfl⟩, ⟨firstProgram, rfl⟩, compared⟩

/-- An exact polynomial readback supplies the actual retained certificate's original power identity. -/
private def powerIdentityOfPolynomialRead
    (polynomial : GaussianPolynomial) (parameter : Canonical) (degree : RootDegree)
    (read : polynomial = rootPolynomial parameter degree)
    {ambient : Box} (track : WindingOneTrack polynomial ambient) (certificate : CertifiedName track) :
    Provenance.Power.PowerIdentity certificate.value degree.value parameter := by
  cases read
  exact certificate.power_identity

/-- The actual interior numerical root retains the exact original chord parameter's power identity.

The supplied root certificate and its complete track are only transported
through the cached polynomial's defining readback. The original bridge's
affine-parameter equality then identifies the coefficient; no root or
replacement channel is constructed.
-/
def program_power_identity
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val} {clock : Rational} {inside : InteriorStep.Inside clock}
    {cached : InteriorStep.Cached bridge.val inputs clock inside}
    (program : InteriorStep.Cached.Program cached) :
    Provenance.Power.PowerIdentity program.root.value degree.value (Affine.line source (target - source) clock) := by
  have polynomialRead : cached.polynomial.val =
      rootPolynomial (Affine.line source (target - source) clock) degree :=
    cached.polynomial.property.trans
      ((congrArg (fun actual => actual.connection.polynomialAt clock) bridge.property).trans
        (Unit.Move.Interpolation.unitMoveBridge_polynomialAt
          sourceUnit targetUnit degree degreeTwo small index clock))
  exact powerIdentityOfPolynomialRead cached.polynomial.val
    (Affine.line source (target - source) clock) degree polynomialRead program.track program.root

/-- The supplied anchored normalized interior program satisfies its original affine-parameter power equation.

The original interior root supplies its exact chord equation. Dividing by
the same apart denominator with unit degree power preserves that equation,
and the supplied anchor multiplies its coefficient. Scalar readbacks
transport the resulting equation to the retained quotient and product.
-/
def anchoredProgram_power_identity
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val} {clock : Rational} {inside : InteriorStep.Inside clock}
    {cached : InteriorStep.Cached bridge.val inputs clock inside}
    (program : InteriorStep.Cached.Program cached)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (denominatorUnit : Provenance.Power.PowerIdentity denominator degree.value 1)
    (normalized : {value : CoherentNamed // value = CoherentNamed.div program.root.value denominator apart})
    {anchorParameter : Canonical} (anchor : CoherentNamed)
    (anchorEquation : Provenance.Power.PowerIdentity anchor degree.value anchorParameter)
    (product : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    Provenance.Power.PowerIdentity product.val degree.value
      (anchorParameter * Affine.line source (target - source) clock) := by
  let parameter := Affine.line source (target - source) clock
  have originalEquation : Provenance.Power.PowerIdentity program.root.value degree.value parameter :=
    program_power_identity sourceUnit targetUnit degree degreeTwo small index bridge program
  have powerRead : NamedEquivalent
      (Name.Coherent.Power.namedPower normalized.val degree.value).name
      (Name.Coherent.Power.namedPower program.root.value degree.value).name :=
    CoherentNamed.divPower.power_by_unit program.root.value denominator apart normalized degree.value denominatorUnit
  have normalizedEquation : Provenance.Power.PowerIdentity normalized.val degree.value parameter :=
    powerRead.trans originalEquation
  exact Provenance.Power.PowerIdentity.mul_of_value product anchorEquation normalizedEquation

/-- Compare two actual anchored normalized interior root programs at arbitrary original chord clocks.

The supplied root programs, residual scales, quotient values, products,
denominator guard and anchor are the retained numerical inputs. Independent
raw-root starts and final product starts are preserved. The original root comparison remains
available alongside both supplied normalized values, both supplied products
and their complete finite product comparison.
-/
def anchoredProgramsComparison
    (index : (Source sourceUnit degree degreeTwo).Index)
    (bridge : {value : OwnerBridge
      (Source sourceUnit degree degreeTwo).polynomial
      (Unit.Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
      value = (Move sourceUnit targetUnit degree degreeTwo small).bridge index})
    {inputs : InteriorStep.Inputs bridge.val}
    {firstClock lastClock : Rational}
    {firstClockInside : InteriorStep.Inside firstClock} {lastClockInside : InteriorStep.Inside lastClock}
    {firstCache : InteriorStep.Cached bridge.val inputs firstClock firstClockInside}
    {lastCache : InteriorStep.Cached bridge.val inputs lastClock lastClockInside}
    (firstProgram : InteriorStep.Cached.Program firstCache)
    (lastProgram : InteriorStep.Cached.Program lastCache)
    (firstScale : {value : Rational //
      value = residualScale firstCache.polynomial.val firstCache.owner.val.box firstProgram.track})
    (lastScale : {value : Rational //
      value = residualScale lastCache.polynomial.val lastCache.owner.val.box lastProgram.track})
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (firstNormalized : {value : CoherentNamed // value = CoherentNamed.div firstProgram.root.value denominator apart})
    (lastNormalized : {value : CoherentNamed // value = CoherentNamed.div lastProgram.root.value denominator apart})
    (anchor : CoherentNamed)
    (firstProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor firstNormalized.val})
    (lastProduct : {value : CoherentNamed // value = CoherentNamed.mul anchor lastNormalized.val})
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    {movementAllowance samplingAllowance denominatorAllowance quotientAllowance : Rational}
    {anchorAllowance bridgeAllowance : Rational}
    (movementPositive : 0 < movementAllowance) (samplingPositive : 0 < samplingAllowance)
    (denominatorPositive : 0 < denominatorAllowance) (quotientPositive : 0 < quotientAllowance)
    (anchorPositive : 0 < anchorAllowance) (bridgePositive : 0 < bridgeAllowance) :
    let rawBound := 128 * normSq
      (Affine.line source (target - source) lastClock - Affine.line source (target - source) firstClock) +
        movementAllowance
    let numeratorBound := 2 * (samplingAllowance + 2 * (rawBound + samplingAllowance))
    let normalizedBound := 4 * Approximation.Rational.Budget.Quotient.quotientBound 1
      (Name.Sampling.approximation firstProgram.root.value.name).centerBound
      (Name.Sampling.approximation denominator.name).centerBound
      (Name.Coherent.Division.SampleEquivalence.commonLower apart apart)
      numeratorBound denominatorAllowance + quotientAllowance
    let productBound := 2 * (anchorAllowance * (Name.Sampling.approximation lastNormalized.val.name).centerBound +
      (Name.Sampling.approximation anchor.name).centerBound * normalizedBound) + anchorAllowance + normalizedBound
    (targetProgram : {value : InteriorStep.Cached.Program lastCache // value = lastProgram}) ×
      (sourceProgram : {value : InteriorStep.Cached.Program firstCache // value = firstProgram}) ×
        (_movement : Equivalence.Comparison targetProgram.val.root.approximation sourceProgram.val.root.approximation
          rootTargetStart rootSourceStart rawBound) ×
          (_targetNormalized : {value : CoherentNamed // value = lastNormalized.val}) ×
            (_sourceNormalized : {value : CoherentNamed // value = firstNormalized.val}) ×
              (targetProduct : {value : CoherentNamed // value = lastProduct.val}) ×
                (sourceProduct : {value : CoherentNamed // value = firstProduct.val}) ×
                  Equivalence.Comparison (Name.Sampling.approximation targetProduct.val.name)
                    (Name.Sampling.approximation sourceProduct.val.name) targetStart sourceStart
                    (2 * (bridgeAllowance + 2 * (productBound + bridgeAllowance))) := by
  let movement := programs_displacement_comparison sourceUnit targetUnit degree degreeTwo small
    index bridge firstProgram lastProgram firstScale lastScale rootTargetStart rootSourceStart movementPositive
  let raw := movement.2.2.withSamples lastProgram.root.approximation firstProgram.root.approximation
    (fun stage => congrArg
      (fun program : InteriorStep.Cached.Program lastCache => program.root.approximation.sample stage)
      movement.1.property.symm)
    (fun stage => congrArg
      (fun program : InteriorStep.Cached.Program firstCache => program.root.approximation.sample stage)
      movement.2.1.property.symm)
  let targetSampling := (Equivalent.toNamed_sampling lastProgram.root.approximation).compare
    0 rootTargetStart samplingAllowance samplingPositive
  let sourceSampling := (Equivalent.toNamed_sampling firstProgram.root.approximation).symm.compare
    rootSourceStart 0 samplingAllowance samplingPositive
  let sampledNumerators := targetSampling.trans (raw.trans sourceSampling)
  let numerators := sampledNumerators.withSamples
    (Name.Sampling.approximation lastProgram.root.value.name)
    (Name.Sampling.approximation firstProgram.root.value.name)
    (fun stage => congrArg
      (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample stage)
      lastProgram.root.value_approximation)
    (fun stage => congrArg
      (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample stage)
      firstProgram.root.value_approximation)
  let denominatorComparison := (NamedEquivalent.refl denominator.name).compare
    0 0 denominatorAllowance denominatorPositive
  let quotients := Name.Coherent.Division.Equivalence.coherentDiv_comparison
    lastProgram.root.value firstProgram.root.value denominator denominator apart apart
    numerators denominatorComparison 0 0 quotientAllowance quotientPositive
  let normalized := quotients.withSamples (Name.Sampling.approximation lastNormalized.val.name)
    (Name.Sampling.approximation firstNormalized.val.name)
    (fun stage => congrArg
      (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample stage) lastNormalized.property)
    (fun stage => congrArg
      (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample stage) firstNormalized.property)
  let products := Name.Coherent.Arithmetic.Product.Congruence.commonAnchorComparison
    firstNormalized.val lastNormalized.val anchor firstProduct lastProduct normalized
    anchorPositive bridgePositive targetStart sourceStart
  exact ⟨movement.1, movement.2.1, movement.2.2, ⟨lastNormalized.val, rfl⟩,
    ⟨firstNormalized.val, rfl⟩, products⟩

/-- The fixed sensitivity for comparing two anchored normalized root observations.

The original root, denominator, anchor and quotient magnitude bounds are
fixed before choosing subdivision clocks. The denominator floor is the
same positive lower quadrance retained by the original apartness witness.
-/
@[expose] def comparisonCoefficient
    (rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower : Rational) : Rational :=
  4 * (2 * normalizedCeiling + 1) +
    4 * (2 * anchorCeiling + 1) *
      (8 * (522 * denominatorCeiling + rootCeiling) / (lower * lower) + 1) + 6

/-- Nonnegative retained magnitude ceilings give a nonnegative fixed comparison sensitivity. -/
theorem comparisonCoefficient_nonnegative
    {rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower : Rational}
    (rootNonnegative : 0 ≤ rootCeiling) (denominatorNonnegative : 0 ≤ denominatorCeiling)
    (anchorNonnegative : 0 ≤ anchorCeiling) (normalizedNonnegative : 0 ≤ normalizedCeiling)
    (lowerPositive : 0 < lower) :
    0 ≤ comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower := by
  have sumNonnegative (first second : Rational) (firstNonnegative : 0 ≤ first)
      (secondNonnegative : 0 ≤ second) : 0 ≤ first + second :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)
  have n522Nonnegative : (0 : Rational) ≤ 522 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 522) (Nat.zero_le 522)
  have quotientNonnegative :
      0 ≤ 8 * (522 * denominatorCeiling + rootCeiling) / (lower * lower) + 1 :=
    sumNonnegative _ _ (Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (sumNonnegative _ _ (Arithmetic.mul_nonneg_direct n522Nonnegative denominatorNonnegative) rootNonnegative))
      (Arithmetic.mul_nonneg_direct lowerPositive.le lowerPositive.le)) (by decide)
  have normalizedWeightNonnegative : 0 ≤ 2 * normalizedCeiling + 1 :=
    sumNonnegative _ _ (Arithmetic.mul_nonneg_direct (by decide) normalizedNonnegative) (by decide)
  have anchorWeightNonnegative : 0 ≤ 2 * anchorCeiling + 1 :=
    sumNonnegative _ _ (Arithmetic.mul_nonneg_direct (by decide) anchorNonnegative) (by decide)
  exact sumNonnegative _ _ (sumNonnegative _ _
    (Arithmetic.mul_nonneg_direct (by decide) normalizedWeightNonnegative)
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) anchorWeightNonnegative) quotientNonnegative)) (by decide)

/-- A positive request gives a positive subdivision allowance before choosing any clocks.

All magnitude ceilings and the denominator floor are fixed inputs. The
same coefficient is used by the retained finite-comparison payment.
-/
theorem comparisonAllowance_positive
    {requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower : Rational}
    (requestedPositive : 0 < requested) (rootNonnegative : 0 ≤ rootCeiling)
    (denominatorNonnegative : 0 ≤ denominatorCeiling) (anchorNonnegative : 0 ≤ anchorCeiling)
    (normalizedNonnegative : 0 ≤ normalizedCeiling) (lowerPositive : 0 < lower) :
    0 < Weighted.allowance requested
      (comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower) :=
  Weighted.allowance_positive requestedPositive
    (comparisonCoefficient_nonnegative rootNonnegative denominatorNonnegative anchorNonnegative
      normalizedNonnegative lowerPositive)

/-- Retain the fixed comparison allowance and select its first sufficient unit-chord depth.

The ceilings, denominator floor and requested tolerance are fixed before any
subdivision clock is chosen. The same saved allowance pays the geometric search
and the eventual six independent comparison requests.
-/
def prepareComparisonClocks (first finish : Canonical)
    (requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower : Rational)
    (requestedPositive : 0 < requested) (rootNonnegative : 0 ≤ rootCeiling)
    (denominatorNonnegative : 0 ≤ denominatorCeiling) (anchorNonnegative : 0 ≤ anchorCeiling)
    (normalizedNonnegative : 0 ≤ normalizedCeiling) (lowerPositive : 0 < lower)
    (initial : Nat) :
    (allowance : {value : Rational // value = Weighted.allowance requested
      (comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower)}) ×
      Search.Selection (normSq (finish - first)) initial allowance.val := by
  let allowance := Weighted.allowance requested
    (comparisonCoefficient rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower)
  have positive : 0 < allowance := comparisonAllowance_positive requestedPositive rootNonnegative
    denominatorNonnegative anchorNonnegative normalizedNonnegative lowerPositive
  let selection := Search.Selection.build (normSq (finish - first))
    (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg (finish - first)) initial allowance positive
  exact ⟨⟨allowance, rfl⟩, selection⟩

/-- One fixed uniform sensitivity pays the original nested interior comparison tolerance.

The first-root and last-normalized sampler bounds are bounded by the
supplied preselection ceilings. Every comparison allowance is the same
positive scalar; the original unit-chord displacement must also meet it.
-/
theorem comparison_tolerance_payment
    (requested rootCeiling denominatorCeiling anchorCeiling normalizedCeiling lower
      displacement firstRootBound lastNormalizedBound : Rational)
    (requestedPositive : 0 < requested) (rootNonnegative : 0 ≤ rootCeiling)
    (denominatorNonnegative : 0 ≤ denominatorCeiling) (anchorNonnegative : 0 ≤ anchorCeiling)
    (normalizedNonnegative : 0 ≤ normalizedCeiling) (lowerPositive : 0 < lower)
    (displacementNonnegative : 0 ≤ displacement) (firstRootNonnegative : 0 ≤ firstRootBound)
    (firstRootOrder : firstRootBound ≤ rootCeiling)
    (lastNormalizedOrder : lastNormalizedBound ≤ normalizedCeiling) :
    let quotientCoefficient := 8 * (522 * denominatorCeiling + rootCeiling) / (lower * lower) + 1
    let coefficient := 4 * (2 * normalizedCeiling + 1) +
      4 * (2 * anchorCeiling + 1) * quotientCoefficient + 6
    let allowance := Weighted.allowance requested coefficient
    displacement ≤ allowance →
    let rawBound := 128 * displacement + allowance
    let numeratorBound := 2 * (allowance + 2 * (rawBound + allowance))
    let normalizedBound := 4 * Quotient.quotientBound 1 firstRootBound denominatorCeiling lower
      numeratorBound allowance + allowance
    let productBound := 2 * (allowance * lastNormalizedBound + anchorCeiling * normalizedBound) +
      allowance + normalizedBound
    0 < allowance ∧ 2 * (allowance + 2 * (productBound + allowance)) ≤ requested := by
  let quotientCoefficient := 8 * (522 * denominatorCeiling + rootCeiling) / (lower * lower) + 1
  let coefficient := 4 * (2 * normalizedCeiling + 1) +
    4 * (2 * anchorCeiling + 1) * quotientCoefficient + 6
  let allowance := Weighted.allowance requested coefficient
  let rawBound := 128 * displacement + allowance
  let numeratorBound := 2 * (allowance + 2 * (rawBound + allowance))
  let normalizedBound := 4 * Quotient.quotientBound 1 firstRootBound denominatorCeiling lower
    numeratorBound allowance + allowance
  let productBound := 2 * (allowance * lastNormalizedBound + anchorCeiling * normalizedBound) +
    allowance + normalizedBound
  change displacement ≤ allowance →
    0 < allowance ∧ 2 * (allowance + 2 * (productBound + allowance)) ≤ requested
  intro displacementPaid
  have sumNonnegative (first second : Rational) (firstNonnegative : 0 ≤ first)
      (secondNonnegative : 0 ≤ second) : 0 ≤ first + second :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)
  have n128Nonnegative : (0 : Rational) ≤ 128 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 128) (Nat.zero_le 128)
  have n512Nonnegative : (0 : Rational) ≤ 512 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 512) (Nat.zero_le 512)
  have coefficientNonnegative : 0 ≤ coefficient :=
    comparisonCoefficient_nonnegative rootNonnegative denominatorNonnegative anchorNonnegative
      normalizedNonnegative lowerPositive
  have allowancePositive : 0 < allowance := Weighted.allowance_positive requestedPositive coefficientNonnegative
  have rawNonnegative : 0 ≤ rawBound :=
    sumNonnegative _ _ (Arithmetic.mul_nonneg_direct n128Nonnegative displacementNonnegative) allowancePositive.le
  have numeratorNonnegative : 0 ≤ numeratorBound :=
    Arithmetic.mul_nonneg_direct (by decide)
      (sumNonnegative _ _ allowancePositive.le (Arithmetic.mul_nonneg_direct (by decide)
        (sumNonnegative _ _ rawNonnegative allowancePositive.le)))
  have displacementScaled := Arithmetic.mul_le_mul_of_nonneg_left_direct displacementPaid n512Nonnegative
  have numeratorPaid : numeratorBound ≤ 522 * allowance := by
    have scalar : numeratorBound = 512 * displacement + 10 * allowance := by
      dsimp only [numeratorBound, rawBound]
      ring1
    exact scalar.trans_le ((Arithmetic.add_le_add_direct displacementScaled
      (Fraction.Order.Basic.le_refl (10 * allowance))).trans_eq (by ring1))
  have quotientOrder := Quotient.quotientBound_mono
    (show (0 : Rational) ≤ 1 by decide) firstRootNonnegative numeratorNonnegative allowancePositive.le lowerPositive
    firstRootOrder (Fraction.Order.Basic.le_refl denominatorCeiling)
    numeratorPaid (Fraction.Order.Basic.le_refl allowance) denominatorNonnegative
  have quotientRead :
      4 * Quotient.quotientBound 1 rootCeiling denominatorCeiling lower (522 * allowance) allowance + allowance =
        quotientCoefficient * allowance := by
    dsimp only [quotientCoefficient]
    unfold Quotient.quotientBound
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have normalizedPaid : normalizedBound ≤ quotientCoefficient * allowance :=
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct quotientOrder (show (0 : Rational) ≤ 4 by decide))
      (Fraction.Order.Basic.le_refl allowance)).trans_eq quotientRead
  have firstTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct lastNormalizedOrder allowancePositive.le
  have secondTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct normalizedPaid anchorNonnegative
  have productOrder := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstTerm secondTerm) (show (0 : Rational) ≤ 2 by decide))
      (Fraction.Order.Basic.le_refl allowance)) normalizedPaid
  have productPaid : productBound ≤
      ((2 * normalizedCeiling + 1) + (2 * anchorCeiling + 1) * quotientCoefficient) * allowance :=
    productOrder.trans_eq (by ring1)
  have finalOrder := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl allowance)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct productPaid (Fraction.Order.Basic.le_refl allowance))
        (show (0 : Rational) ≤ 2 by decide))) (show (0 : Rational) ≤ 2 by decide)
  have finalPaid : 2 * (allowance + 2 * (productBound + allowance)) ≤ coefficient * allowance :=
    finalOrder.trans_eq (by dsimp only [coefficient]; ring1)
  exact ⟨allowancePositive,
    finalPaid.trans (Weighted.mul_allowance_le requestedPositive.le coefficientNonnegative)⟩

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

end
