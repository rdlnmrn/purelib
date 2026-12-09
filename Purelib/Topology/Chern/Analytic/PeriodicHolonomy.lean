module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Composition
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.SlopeBounds
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
import Purelib.Approximation.Gaussian.Coherent.FiniteSum
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega

/-! Finite-prefix Chern comparison by cancellation of the oriented links of a periodic torus grid. -/

public section
namespace Purelib.Topology.Chern.Analytic

open Purelib.Approximation.Gaussian
open Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Coherent.Additive.Sum (sumNamed sumNamed_respects)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Arithmetic.Add (coherentAdd_comm coherentAdd_assoc)
open Purelib.Data.Gaussian.Basic (Canonical)
open PrincipalLogarithm
open TorusGrid (Grid LinkConfig finNext finSumInt)

namespace PeriodicSum

/-- Sum the original coherent channels in row and column order. -/
@[expose] def total (g : Grid) (f : Fin g.nx → Fin g.ny → CoherentNamed) : CoherentNamed :=
  sumNamed fun i => sumNamed (f i)

private def snoc : {n : Nat} → (f : Fin (n + 1) → CoherentNamed) →
    NamedEquivalent (sumNamed f).name ((sumNamed fun i : Fin n => f i.castSucc).add (f (Fin.last n))).name
  | 0, f => coherentAdd_comm _ _
  | n + 1, f => by
    have tail := snoc (fun i : Fin (n + 1) => f i.succ)
    exact (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl (f 0).name) tail).trans
      (coherentAdd_assoc _ _ _).symm

private def rotate {n : Nat} (hn : 0 < n) (f : Fin n → CoherentNamed) :
    NamedEquivalent (sumNamed fun i => f (finNext hn i)).name (sumNamed f).name := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    have tail (i : Fin m) : finNext hn i.castSucc = i.succ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt))
    have last : finNext hn (Fin.last m) = (0 : Fin (m + 1)) := Fin.ext (Nat.mod_self (m + 1))
    have step (i : Fin m) : NamedEquivalent (f (finNext hn i.castSucc)).name (f i.succ).name := by
      rw [tail]; exact NamedEquivalent.refl _
    have endEq : NamedEquivalent (f (finNext hn (Fin.last m))).name (f 0).name := by
      rw [last]; exact NamedEquivalent.refl _
    exact (snoc (fun i => f (finNext hn i))).trans
      ((coherentAdd_respects _ _ _ _ (sumNamed_respects _ _ step) endEq).trans (coherentAdd_comm _ _))

private def add {g : Grid} (f h : Fin g.nx → Fin g.ny → CoherentNamed) :
    NamedEquivalent (total g (fun i j => (f i j).add (h i j))).name ((total g f).add (total g h)).name :=
  (sumNamed_respects _ _ (fun i => Coherent.FiniteSum.sumNamed_add (f i) (h i))).trans
    (Coherent.FiniteSum.sumNamed_add _ _)

private def signedSum : {n : Nat} → (x y : Fin n → CoherentNamed) → (c : Fin n → Int) →
    (∀ i, TurnLaw (x i) (y i) (c i)) → TurnLaw (sumNamed x) (sumNamed y) (finSumInt c)
  | 0, _, _, _, _ => TurnLaw.ofEquivalent (NamedEquivalent.refl _)
  | n + 1, x, y, c, law => TurnLaw.add (law 0)
      (signedSum (fun i : Fin n => x i.succ) (fun i => y i.succ) (fun i => c i.succ) (fun i => law i.succ))

/-- Finite-prefix agreement with a signed correction at every cell adds to the exact grid sum of those corrections. -/
def signed {g : Grid} (x y : Fin g.nx → Fin g.ny → CoherentNamed) (c : Fin g.nx → Fin g.ny → Int)
    (law : ∀ i j, TurnLaw (x i j) (y i j) (c i j)) : TurnLaw (total g x) (total g y) (g.gridSumInt c) :=
  signedSum _ _ _ (fun i => signedSum _ _ _ (law i))

/-- Periodicity rearranges four oriented edge sums into horizontal and vertical conjugate pairs. -/
def boundary {g : Grid} (x y cx cy : Fin g.nx → Fin g.ny → CoherentNamed) :
    NamedEquivalent (total g (fun i j => (((x i j).add (y (g.nextX i) j)).add (cx i (g.nextY j))).add (cy i j))).name
      (total g (fun i j => ((x i j).add (cx i j)).add ((y i j).add (cy i j)))).name := by
  let xs := total g x
  let ys := total g y
  let cs := total g cx
  let ds := total g cy
  let north := fun i j => y (g.nextX i) j
  let west := fun i j => cx i (g.nextY j)
  have ny : NamedEquivalent (total g north).name ys.name := rotate g.hx (fun i => sumNamed (y i))
  have wc : NamedEquivalent (total g west).name cs.name := sumNamed_respects _ _ (fun i => rotate g.hy (cx i))
  have first := (add x north).trans (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl xs.name) ny)
  have three := (add (fun i j => (x i j).add (north i j)) west).trans
    (coherentAdd_respects _ (xs.add ys) _ cs first wc)
  have four := (add (fun i j => ((x i j).add (north i j)).add (west i j)) cy).trans
    (coherentAdd_respects _ ((xs.add ys).add cs) _ ds three (NamedEquivalent.refl ds.name))
  have pair := (coherentAdd_assoc (xs.add ys) cs ds).trans (Coherent.Additive.coherentAdd_interchange xs ys cs ds)
  have regroup := (add (fun i j => (x i j).add (cx i j)) (fun i j => (y i j).add (cy i j))).trans
    (coherentAdd_respects _ (xs.add cs) _ (ys.add ds) (add x cx) (add y cy))
  exact four.trans (pair.trans regroup.symm)

end PeriodicSum

namespace Plaquette

/-- Left-associated sum of the four signed principal logarithms in oriented boundary order. -/
@[expose] def linkLogSum {g : Grid} (cfg : LinkConfig g) (i : Fin g.nx) (j : Fin g.ny) : CoherentNamed :=
  let a := (chart _ (cfg.linkX_ne_zero i j)).output
  let b := (chart _ (cfg.linkY_ne_zero (g.nextX i) j)).output
  let c := (chart _ (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))).output
  let d := (chart _ (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))).output
  ((a.add b).add c).add d

/-- The logarithm of the holonomy differs from the oriented link sum by its exact plaquette integer. -/
abbrev Law {g : Grid} (cfg : LinkConfig g) (i : Fin g.nx) (j : Fin g.ny) :=
  TurnLaw (linkLogSum cfg i j) (chart _ (cfg.holonomy_ne_zero i j)).output (DiscreteChern.plaquetteInt cfg i j)

/-- The four original nonzero links determine the signed plaquette logarithm law.
Each successive product uses the exact ray correction for that pair of Gaussian rationals. -/
def logarithms {g : Grid} (cfg : LinkConfig g) (i : Fin g.nx) (j : Fin g.ny) : Law cfg i j := by
  let ha := cfg.linkX_ne_zero i j
  let hb := cfg.linkY_ne_zero (g.nextX i) j
  let hc := Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j))
  let hd := Canonical.conj_ne_zero (cfg.linkY_ne_zero i j)
  let hab := Canonical.mul_ne_zero ha hb
  exact ((multiplication ha hb).turns.append (multiplication hab hc)).append
    (multiplication (Canonical.mul_ne_zero hab hc) hd)

/-- The radial part of an edge logarithm is the principal logarithm of its positive squared norm. -/
@[expose] def radialLog (z : Canonical) (nz : z ≠ 0) : CoherentNamed :=
  (chart _ (Canonical.mul_ne_zero nz (Canonical.conj_ne_zero nz))).output

/-- Sum the principal logarithms of the actual plaquette holonomies in the periodic grid. -/
@[expose] def holonomySum {g : Grid} (cfg : LinkConfig g) : CoherentNamed :=
  PeriodicSum.total g fun i j => (chart _ (cfg.holonomy_ne_zero i j)).output

/-- Total radial logarithm of the original horizontal and vertical links. -/
@[expose] def radialSum {g : Grid} (cfg : LinkConfig g) : CoherentNamed :=
  PeriodicSum.total g fun i j => (radialLog _ (cfg.linkX_ne_zero i j)).add (radialLog _ (cfg.linkY_ne_zero i j))

/-- The logarithms of all plaquette holonomies recover the exact discrete Chern number as the full-turn count.

Periodicity pairs each oriented link with its conjugate. Their radial logarithms remain in the result
for arbitrary non-unit links. -/
def chern {g : Grid} (cfg : LinkConfig g) :
    TurnLaw (holonomySum cfg) (radialSum cfg) (DiscreteChern.discreteChern cfg) := by
  have cellLaw := PeriodicSum.signed _ _ _ (logarithms cfg)
  have paired := PeriodicSum.boundary
    (fun i j => (chart _ (cfg.linkX_ne_zero i j)).output)
    (fun i j => (chart _ (cfg.linkY_ne_zero i j)).output)
    (fun i j => (chart _ (Canonical.conj_ne_zero (cfg.linkX_ne_zero i j))).output)
    (fun i j => (chart _ (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))).output)
  have edges := PeriodicSum.signed _ _ _ (fun i j => TurnLaw.add
    (conjugate_mul _ (cfg.linkX_ne_zero i j)).turns (conjugate_mul _ (cfg.linkY_ne_zero i j)).turns)
  have result := TurnLaw.compose (TurnLaw.reverse cellLaw) (TurnLaw.compose (TurnLaw.ofEquivalent paired) edges)
  unfold DiscreteChern.discreteChern
  exact (show ∀ a b : Int, -b + (0 + a) = a - b by intro a b; omega0) _ _ ▸ result

/-- For a unit link the radial logarithm is operationally zero on every finite prefix. -/
def radialLog_unit (z : Canonical) (nz : z ≠ 0) (unit : z.normSq = 1) :
    NamedEquivalent (radialLog z nz).name (CoherentNamed.Coherence.exact 0).name := by
  have pair : z * z.conj = 1 :=
    (Canonical.mul_conj z).trans (congrArg (fun r => (⟨r, 0⟩ : Canonical)) unit)
  unfold radialLog
  rw [output_congr pair _ (by decide)]
  exact AxisAngle.zero.unit_output (by decide)

/-- For a grid of unit links, the holonomy sum is the Chern integer times the original full-turn channel. -/
def unitHolonomy {g : Grid} (cfg : LinkConfig g)
    (x : ∀ i j, (cfg.linkX i j).normSq = 1) (y : ∀ i j, (cfg.linkY i j).normSq = 1) :
    Name.Coherent.Law.Basic.BitLaw (holonomySum cfg)
      (Coherent.Additive.Multiple.intMultiple (DiscreteChern.discreteChern cfg) fullTurn) := by
  let zero := CoherentNamed.Coherence.exact 0
  have pair (i j) := (coherentAdd_respects _ zero _ zero
    (radialLog_unit _ (cfg.linkX_ne_zero i j) (x i j))
    (radialLog_unit _ (cfg.linkY_ne_zero i j) (y i j))).trans (Arithmetic.Add.coherentAdd_zero_right zero)
  have total : NamedEquivalent (radialSum cfg).name zero.name :=
    Coherent.FiniteSum.sumNamed_zero _ (fun i => Coherent.FiniteSum.sumNamed_zero _ (pair i))
  let turn := Coherent.Additive.Multiple.intMultiple (DiscreteChern.discreteChern cfg) fullTurn
  exact Name.Coherent.Law.Basic.BitLaw.ofEquivalent ((chern cfg).equivalent.trans
    ((coherentAdd_respects _ zero turn turn total (NamedEquivalent.refl _)).trans
      (Arithmetic.Add.coherentAdd_zero_left turn)))

end Plaquette
end Purelib.Topology.Chern.Analytic
