module

public import Purelib.RootIsolation.Progressive.Power.LoopTraversal
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.RootIsolation.Progressive.Power.LiftEdges

/-! # The retained first product of the original reversed circuit suffix -/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)

/-- The actual fourth-quarter suffix has a nonempty original move word. -/
public theorem toEnd_lower_moves_positive {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo}
    (lower : SourceOutputs actual (Quarter.unitCircuitMultiplier .fourth)) (cache : ToEnd lower) :
    0 < cache.chain.sourceVertices.length := by
  let start := (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex lower.occurrence)).value
  let moves := (Polygon.Chain.edges start cache.chain.vertices).length
  have expanded : 0 < 3 * moves :=
    (toEnd_lower_edges_positive lower cache).trans_eq (cache.chain.liftParameterEdges_length)
  have positive : 0 < moves := Nat.pos_of_ne_zero (fun zero =>
    Nat.not_lt_zero _ (Eq.mp (congrArg (fun count : Nat => 0 < 3 * count) zero) expanded))
  exact positive.trans_eq (cache.chain.originalParameterEdges_length)

/-- Compare the reversed suffix's first actual path product to its saved terminal normalization.

The terminal robust entry belongs to the traversal's actual final edge.
Its selected label also indexes the normalization's original numerator.
Both products use the supplied common anchor and the same denominator.
-/
public def compareToEndPointTraversalFirstProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (phases : cache.Phases) (index : Fin degree.value)
    (normalization : NormalizedToEnd outputs cache index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.chain)
    (traversal : EdgeEntries.PointTraversal cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests)
    (positive : 0 < cache.chain.sourceVertices.length)
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalization.first}) :
    (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name := by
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
  exact EdgeEntries.PointTraversal.compareFinalProduct cache.chain cache.sources cache.target cache.saved.edges
    cache.roots phases (outputs.label index) denominator.1 denominator.2 anchor requests traversal positive
    ⟨normalization.first, normalized⟩ reference

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
