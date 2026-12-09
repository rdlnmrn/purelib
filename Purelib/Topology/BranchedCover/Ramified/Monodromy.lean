module

public import Purelib.Topology.BranchedCover.Ramified.Polygon
public import Purelib.Data.Fin.Bijection.Power
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin

/-!
# Vertex permutations of ramified polygon attachments

Passing from the incoming upper edge to the lower hemisphere and back to the
outgoing upper edge computes a vertex-link permutation from the original
edge bijections. Successive powers of one monodromy give that same monodromy
at every positive base vertex and its inverse degree power at vertex zero.
-/

public section

namespace Purelib.Topology.BranchedCover.Ramified.Polygon

open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Nat
open Bijection

/-- Read one turn of a vertex link from the original incoming and outgoing edges.

The inverse incoming bijection selects the matching lower face. Its outgoing
bijection then gives the upper sheet reached after passing that same vertex. -/
@[expose] def vertexLink {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) (base : Fin baseCount) :
    Bijection sheets sheets :=
  (lower base).comp (lower (Predecessor.cyclicPredecessor positive base)).reverse

/-- The vertex-link forward map retains the incoming inverse and outgoing forward maps. -/
theorem vertexLink_forward {sheets baseCount : Nat} (positive : 0 < baseCount)
    (lower : Fin baseCount → Bijection sheets sheets) (base : Fin baseCount) (sheet : Fin sheets) :
    (vertexLink positive lower base).forward sheet =
      (lower base).forward ((lower (Predecessor.cyclicPredecessor positive base)).backward sheet) := rfl

/-- Label lower polygon edges by successive powers of the original monodromy. -/
@[expose] def cyclicLower {sheets baseCount : Nat} (monodromy : Bijection sheets sheets)
    (base : Fin baseCount) : Bijection sheets sheets :=
  power monodromy base.val

/-- Every positive base vertex has the original cyclic monodromy as its link action. -/
theorem cyclic_vertexLink_succ {sheets degree : Nat} (positive : 0 < degree + 1)
    (monodromy : Bijection sheets sheets) (base : Fin degree) (sheet : Fin sheets) :
    (vertexLink positive (cyclicLower monodromy) base.succ).forward sheet =
      monodromy.forward sheet := by
  have previous : Predecessor.cyclicPredecessor positive base.succ = base.castSucc := by
    rw [Predecessor.cyclicPredecessor_of_ne_zero positive base.succ (Nat.succ_ne_zero _)]
    apply Fin.ext
    exact Nat.add_sub_cancel base.val 1
  rw [vertexLink_forward, previous]
  exact power_succ_cancel_forward monodromy base.val sheet

/-- Vertex zero has the inverse degree power of the original monodromy.

This is the closing link at the end of the polygon. The incoming last edge
retains the degree-th power and the outgoing first edge retains the identity. -/
theorem cyclic_vertexLink_zero {sheets degree : Nat} (positive : 0 < degree + 1)
    (monodromy : Bijection sheets sheets) (sheet : Fin sheets) :
    (vertexLink positive (cyclicLower monodromy) 0).forward sheet =
      (power monodromy.reverse degree).forward sheet := by
  rw [vertexLink_forward]
  have first : (0 : Fin (degree + 1)) = ⟨0, positive⟩ := by
    apply Fin.ext
    exact Fin.val_zero _
  rw [first, Predecessor.cyclicPredecessor_zero]
  change (power monodromy (degree + 1 - 1)).backward sheet =
    (power monodromy.reverse degree).forward sheet
  rw [Nat.add_sub_cancel]
  exact (power_reverse_forward monodromy degree sheet).symm

/-- A single-cycle monodromy gives a connected link at every positive base vertex. -/
theorem cyclic_vertexLink_succ_isSingleCycle {sheets degree : Nat}
    (positive : 0 < degree + 1) {monodromy : Bijection sheets sheets}
    (cycle : IsSingleCycle monodromy) (base : Fin degree) :
    IsSingleCycle (vertexLink positive (cyclicLower monodromy) base.succ) :=
  cycle.of_same (fun sheet => (cyclic_vertexLink_succ positive monodromy base sheet).symm)

/-- Coprime degree gives a connected closing vertex link for a single-cycle monodromy.

The closing link uses the inverse degree power of that same monodromy. The
original Bézout coefficients certify that this power still has one cycle. -/
theorem cyclic_vertexLink_zero_isSingleCycle {sheets degree : Nat}
    (positive : 0 < degree + 1) {monodromy : Bijection sheets sheets}
    (cycle : IsSingleCycle monodromy)
    (coprime : Coprime.Basic.CoprimeCertificate sheets degree) :
    IsSingleCycle (vertexLink positive (cyclicLower monodromy) 0) :=
  ((Cycle.IsSingleCycle.reverse cycle).power_coprime degree coprime).of_same
    (fun sheet => (cyclic_vertexLink_zero positive monodromy sheet).symm)

/-- All vertex links are connected for a cyclic polygon of coprime degree.

Positive vertices use the original single cycle; vertex zero uses its
inverse degree power. Both laws refer to the retained edge bijections. -/
theorem cyclic_vertexLinks_isSingleCycle {sheets degree : Nat}
    (positive : 0 < degree + 1) {monodromy : Bijection sheets sheets}
    (cycle : IsSingleCycle monodromy)
    (coprime : Coprime.Basic.CoprimeCertificate sheets degree)
    (base : Fin (degree + 1)) :
    IsSingleCycle (vertexLink positive (cyclicLower monodromy) base) := by
  refine cases_induction
    (cyclic_vertexLink_zero_isSingleCycle positive cycle coprime) (fun prior => ?_) base
  exact cyclic_vertexLink_succ_isSingleCycle positive cycle prior

end Purelib.Topology.BranchedCover.Ramified.Polygon
