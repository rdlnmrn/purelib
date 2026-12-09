module

public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
public import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving

/-! # The first reversed moving product of the retained normalized circuit suffix -/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)

/-- Compare the actual first reverse visit of the retained suffix's original last move.

The saved terminal label selects the existing normalization's original
numerator. Both compared names use the original denominator and anchor.
-/
public def compareToEndLastMovingProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (phases : cache.Phases) (index : Fin degree.value)
    (normalization : NormalizedToEnd outputs cache index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.chain)
    (traversal : EdgeEntries.PointTraversal cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests)
    (ordinal : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.vertices).length)
    (top : ordinal.val + 1 = (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.vertices).length)
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalization.first}) :
    Equivalence.NamedEquivalent
      (EdgeEntries.PointTraversal.readMoveAt cache.chain cache.sources cache.target cache.saved.edges cache.roots
        phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests
        traversal ordinal EdgeEntries.PointTraversal.MoveReader.reversedInitialProduct).name reference.val.name := by
  let denominator := normalization.denominator
  let finalLabel := EdgeEntries.PointTraversal.finalLabel cache.chain cache.sources cache.target cache.saved.edges
    cache.roots phases (outputs.label index) denominator.1 denominator.2 anchor requests traversal
  let rootName (label : Fin degree.value) :=
    CoherentNamed.ofApproximation (cache.target.robustRoots.get label).output.val.toApproximation
  have labelRead : finalLabel = actual.phase.permutation.forward index :=
    toEnd_pointTraversal_label outputs cache phases index normalization anchor requests traversal
  have normRead : normalization.first = CoherentNamed.div (rootName (actual.phase.permutation.forward index))
      denominator.1 denominator.2 := normalization.firstData.property
  have normalized : normalization.first = CoherentNamed.div (rootName finalLabel) denominator.1 denominator.2 :=
    normRead.trans (congrArg (fun label => CoherentNamed.div (rootName label) denominator.1 denominator.2)
      labelRead.symm)
  exact EdgeEntries.PointTraversal.compareLastMovingProduct cache.chain cache.sources cache.target cache.saved.edges
    cache.roots phases (outputs.label index) denominator.1 denominator.2 anchor requests traversal ordinal top
    ⟨normalization.first, normalized⟩ reference

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
