module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Products
public import Purelib.RootIsolation.Power.Unit.Circuit.Chain.Products

import Purelib.Approximation.Gaussian.Provenance.Power
/-!
# Actual root and product caches along the original retained unit chain

The existing source preparations, numerical edge spine and supplied terminal
are the parents of every root entry. Structural materialization retains the
original cons order, including stationary joins, and later consumes the same
root entries with one supplied common phase factor and unit equation.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib
open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Actual root certificates, outputs and Assignments at every original numerical edge occurrence. -/
@[expose] def RootEntries {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      EdgeEntries chain entries terminal → Type 2
  | _, _, .nil _, _, _, _ => PUnit
  | _, _, .cons _ remaining, entries, terminal, edges =>
    Preparation.Prepared.Roots edges.1 (startPreparation remaining entries.2 terminal).roots ×
      RootEntries remaining entries.2 terminal edges.2

/-- Materialize the original transported root and Family assignment of each same retained edge once.

The next actual preparation supplies its existing Family; the supplied saved
terminal does so only at the final cons. This is the same structural edge and
source spine, without a new path, isolation, matching or endpoint preparation.
-/
def prepareRoots (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → RootEntries chain entries terminal edges
  | _, _, .nil _, _, _, _ => PUnit.unit
  | _, _, .cons _ remaining, entries, terminal, edges =>
    let target := startPreparation remaining entries.2 terminal
    let current := Preparation.Prepared.prepareRoots degree degreeTwo target.canonical target.roots edges.1
    ⟨current, prepareRoots degree degreeTwo remaining entries.2 terminal edges.2⟩

/-- Actual products of every same saved edge-root entry with one supplied common factor. -/
@[expose] def ProductEntries {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → RootEntries chain entries terminal edges →
      GeometricApproximation → Type 2
  | _, _, .nil _, _, _, _, _, _ => PUnit
  | _, _, .cons _ remaining, entries, terminal, edges, roots, factor =>
    Preparation.Prepared.Roots.Products roots.1 factor ×
      ProductEntries remaining entries.2 terminal edges.2 roots.2 factor

/-- Materialize one product per same original transported root in the original edge order.

Every root, Assignment, output, numerical edge and endpoint preparation is
read from the supplied saved spines. The actual common factor and equation
are passed unchanged to each original product constructor; no root stage,
matching selection or endpoint preparation is repeated.
-/
def prepareProducts (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      ProductEntries chain entries terminal edges roots factor
  | _, _, .nil _, _, _, _, _ => PUnit.unit
  | _, _, .cons _ remaining, entries, terminal, edges, roots =>
    ⟨Preparation.Prepared.Roots.prepareProducts degree degreeTwo roots.1 factor unit,
      prepareProducts degree degreeTwo factor unit remaining entries.2 terminal edges.2 roots.2⟩

/-- The same actual per-vertex products at each source occurrence of the original chain. -/
abbrev SourceProducts {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (factor : GeometricApproximation) :=
  List.DependentProduct chain.sourceVertices (fun index => UnitVertex.Prepared.Products
    (List.DependentProduct.get chain.sourceVertices entries index) factor)

/-- Read the same source product at the head, using the supplied terminal products only for an empty chain. -/
@[expose] def startProducts {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {factor : GeometricApproximation} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      SourceProducts chain entries factor → UnitVertex.Prepared.Products terminal factor →
      UnitVertex.Prepared.Products (startPreparation chain entries terminal) factor
  | _, _, .nil _, _, _, _, terminal => terminal
  | _, _, .cons _ _, _, _, products, _ => products.1

open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Power.Unit
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching (unitRebaseMap)

/-- The same per-vertex product owner maps commute with the original chain's degree-indexed transport. -/
@[expose] def ProductsCommute {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    {factor : GeometricApproximation} (products : SourceProducts chain entries factor)
    (terminalProducts : UnitVertex.Prepared.Products terminal factor) : Prop :=
  ∀ index : Fin degree.value,
    Power.Localization.ownerIndex (terminalProducts.canonical.selection
      (Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
        (chain.toPath.finalIndex
          (Fin.cast (Frame.robustChamberFrame_degree
            (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)))) =
      Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
        (chain.toPath.finalIndex
          (Fin.cast (Frame.robustChamberFrame_degree
            (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm
            (Power.Localization.ownerIndex
              ((startProducts chain entries terminal products terminalProducts).canonical.selection index))))

/-- A single original move reads the same degree-indexed rebase matching after its three overlaps. -/
private theorem move_degree_read {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (source target : UnitVertex) (small : Power.Unit.Move.Budget.UnitMoveSmall source.unit target.unit degree degreeTwo)
    (index : Fin degree.value) :
    Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one target.unit) target.unit degree degreeTwo)
      ((unitSmallMovePath source.unit target.unit degree degreeTwo small).finalIndex
        (Fin.cast (Frame.robustChamberFrame_degree
          (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo).symm index)) =
      Fin.cast (reference_degree target.value degree)
        (unitRebaseMap source.unit target.unit degree degreeTwo small
          (Fin.cast (reference_degree target.value degree).symm index)) := by
  have original := unitSmallMovePath_finalIndex_degree source.unit target.unit degree degreeTwo small
    (Fin.cast (Frame.robustChamberFrame_degree
      (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo).symm index)
  apply Fin.ext
  exact congrArg (fun actual : Fin degree.value => actual.val) original

/-- The same original cons transport first reads its rebase matching and then the original tail. -/
private theorem cons_degree_read {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex}
    (small : Power.Unit.Move.Budget.UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish) (index : Fin degree.value) :
    Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
      ((UnitChain.cons small remaining).toPath.finalIndex
        (Fin.cast (Frame.robustChamberFrame_degree
          (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo).symm index)) =
      Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
        (remaining.toPath.finalIndex
          (Fin.cast (Frame.robustChamberFrame_degree
            (nonzero_of_normSq_eq_one middle.unit) middle.unit degree degreeTwo).symm
            (Fin.cast (reference_degree middle.value degree)
              (unitRebaseMap source.unit middle.unit degree degreeTwo small
                (Fin.cast (reference_degree middle.value degree).symm index))))) := by
  have moved := move_degree_read source middle small index
  have middleEq : (unitSmallMovePath source.unit middle.unit degree degreeTwo small).finalIndex
      (Fin.cast (Frame.robustChamberFrame_degree
        (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo).symm index) =
      Fin.cast (Frame.robustChamberFrame_degree
        (nonzero_of_normSq_eq_one middle.unit) middle.unit degree degreeTwo).symm
        (Fin.cast (reference_degree middle.value degree)
          (unitRebaseMap source.unit middle.unit degree degreeTwo small
            (Fin.cast (reference_degree middle.value degree).symm index))) := by
    apply Fin.ext
    exact congrArg (fun actual : Fin degree.value => actual.val) moved
  let finishToDegree := Fin.cast
    (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
  have joined := ChamberPath.finalIndex_append
    (unitSmallMovePath source.unit middle.unit degree degreeTwo small) remaining.toPath
    (Fin.cast (Frame.robustChamberFrame_degree
      (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo).symm index)
  exact (congrArg finishToDegree joined).trans
    (congrArg (fun current => finishToDegree (remaining.toPath.finalIndex current)) middleEq)

open Purelib.RootIsolation.Power.Unit.Circuit.Chain (ProductPayments)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation (selected selected_eq)

/-- Actual per-vertex product owners commute through every original paid cons of the saved chain.

The original ordinary and stationary normalized laws are specialized to the
same saved numeric selections, root Assignments and vertex/edge products.
Structural induction keeps the supplied terminal and every original join;
the hypothesis retains only the internally available quarter/join readings.
-/
theorem products_commute (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    {family : Owner.Family.Basic.OwnerFamily (Polynomial.Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1) :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (_edgeProducts : ProductEntries chain entries terminal edges roots factor.val)
      (products : SourceProducts chain entries factor.val)
      (terminalProducts : UnitVertex.Prepared.Products terminal factor.val),
      ProductPayments chain → ProductsCommute chain entries terminal products terminalProducts
  | _, _, .nil vertex, _, _, _, _, _, _, terminalProducts, _ => by
    intro index
    have roundtrip (position : Fin degree.value) :
        Fin.cast (Frame.robustChamberFrame_degree
          (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo)
          (Fin.cast (Frame.robustChamberFrame_degree
            (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo).symm position) = position := by
      apply Fin.ext
      rfl
    exact (congrArg (fun position : Fin degree.value =>
      Power.Localization.ownerIndex (terminalProducts.canonical.selection position)) (roundtrip index)).trans
        (roundtrip (Power.Localization.ownerIndex (terminalProducts.canonical.selection index))).symm
  | source, finish, .cons (middle := middle) small remaining,
      entries, terminal, edges, roots, edgeProducts, products, terminalProducts, paid => by
    intro index
    let target := startPreparation remaining entries.2 terminal
    let targetProducts := startProducts remaining entries.2 terminal products.2 terminalProducts
    let next (position : Fin degree.value) := Fin.cast (reference_degree middle.value degree)
      (unitRebaseMap source.unit middle.unit degree degreeTwo small
        (Fin.cast (reference_degree middle.value degree).symm position))
    let tailIndex (position : Fin degree.value) :=
      Fin.cast (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
        (remaining.toPath.finalIndex
          (Fin.cast (Frame.robustChamberFrame_degree
            (nonzero_of_normSq_eq_one middle.unit) middle.unit degree degreeTwo).symm position))
    have current := Circuit.Chain.ProductStep.product_ownerIndex
      (first := entries.1) (last := target) (edge := edges.1) (roots := roots.1) (phase := phase)
      (factor := factor) (unit := unit) (firstProducts := products.1) (lastProducts := targetProducts)
      (products := edgeProducts.1) paid.1 index
    have matching : Fin.cast (reference_degree middle.value degree)
        (selected (edges.1.get index).selection) = next index :=
      congrArg (Fin.cast (reference_degree middle.value degree)) (selected_eq (edges.1.get index).selection)
    have currentIndex : Power.Localization.ownerIndex (targetProducts.canonical.selection (next index)) =
        next (Power.Localization.ownerIndex (products.1.canonical.selection index)) :=
      Eq.mp (congrArg (fun position => Power.Localization.ownerIndex (targetProducts.canonical.selection position) =
        next (Power.Localization.ownerIndex (products.1.canonical.selection index))) matching) current
    have later := products_commute degree degreeTwo phase factor unit remaining entries.2 terminal edges.2 roots.2
      edgeProducts.2 products.2 terminalProducts paid.2 (next index)
    exact (congrArg (fun position => Power.Localization.ownerIndex (terminalProducts.canonical.selection position))
      (cons_degree_read small remaining index)).trans
      (later.trans ((congrArg tailIndex currentIndex).trans
        (cons_degree_read small remaining
          (Power.Localization.ownerIndex (products.1.canonical.selection index))).symm))

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
