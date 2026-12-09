module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.QuotientFreeOmega

/-! Composition and reassociation of signed finite-prefix logarithm identities. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent.Law.Basic (BitLaw)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple (intMultiple intMultiple_add)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian
open Basic (Canonical)
open RayCocycle (rayCocycle)

/-- Agreement with a target logarithm after adding the specified signed integer number of full turns. -/
abbrev TurnLaw (source target : CoherentNamed) (count : Int) :=
  BitLaw source (target.add (intMultiple count fullTurn))

namespace TurnLaw

/-- Operationally equal names differ by zero full turns. -/
def ofEquivalent {source target : CoherentNamed} (same : NamedEquivalent source.name target.name) :
    TurnLaw source target 0 :=
  BitLaw.ofEquivalent (same.trans (Arithmetic.Add.coherentAdd_zero_right target).symm)

/-- Applying two consecutive logarithm shifts adds their signed counts. -/
def compose {x y z : CoherentNamed} {i j : Int} (first : TurnLaw x y i) (second : TurnLaw y z j) :
    TurnLaw x z (i + j) := by
  let a := intMultiple i fullTurn
  let b := intMultiple j fullTurn
  have replace := coherentAdd_respects y (z.add b) a a second.equivalent (NamedEquivalent.refl _)
  have combine := (Arithmetic.Add.coherentAdd_comm b a).trans (intMultiple_add fullTurn i j).symm
  exact BitLaw.ofEquivalent (first.equivalent.trans (replace.trans ((Arithmetic.Add.coherentAdd_assoc z b a).trans
    (coherentAdd_respects z z (b.add a) (intMultiple (i + j) fullTurn) (NamedEquivalent.refl _) combine))))

/-- Pointwise addition of two logarithm identities adds their signed turns. -/
def add {x y u v : CoherentNamed} {i j : Int} (left : TurnLaw x y i) (right : TurnLaw u v j) :
    TurnLaw (x.add u) (y.add v) (i + j) := by
  let a := intMultiple i fullTurn
  let b := intMultiple j fullTurn
  have start := coherentAdd_respects x (y.add a) u (v.add b) left.equivalent right.equivalent
  have group := Coherent.Additive.coherentAdd_interchange y a v b
  have finish := coherentAdd_respects (y.add v) (y.add v) (a.add b) (intMultiple (i + j) fullTurn)
    (NamedEquivalent.refl _) (intMultiple_add fullTurn i j).symm
  exact BitLaw.ofEquivalent (start.trans (group.trans finish))

/-- Reading an identity backwards reverses the signed full-turn correction. -/
def reverse {x y : CoherentNamed} {i : Int} (law : TurnLaw x y i) : TurnLaw y x (-i) := by
  let a := intMultiple i fullTurn
  let b := intMultiple (-i) fullTurn
  have zero := (intMultiple_add fullTurn i (-i)).symm
  rw [show i + -i = 0 by omega0] at zero
  have remove := (Arithmetic.Add.coherentAdd_assoc y a b).trans (Arithmetic.Add.addRightZero y (a.add b) zero)
  have replace := coherentAdd_respects x (y.add a) b b law.equivalent (NamedEquivalent.refl _)
  exact BitLaw.ofEquivalent (replace.trans remove).symm

end TurnLaw

private def ray_shift (u v : Canonical) (target : CoherentNamed) :
    NamedEquivalent (sheetOutput (rayCocycle u v) target).name
      (target.add (intMultiple (rayCocycle u v) fullTurn)).name := by
  let w := rayCocycle u v
  have insert (left right : CoherentNamed) (eq : NamedEquivalent left.name right.name) :=
    coherentAdd_respects target target left right (NamedEquivalent.refl _) eq
  by_cases pos : w = 1
  · change NamedEquivalent (sheetOutput w target).name (target.add (intMultiple w fullTurn)).name
    rw [pos]
    exact insert fullTurn (intMultiple 1 fullTurn) (Arithmetic.Add.coherentAdd_zero_right fullTurn).symm
  · by_cases neg : w = -1
    · change NamedEquivalent (sheetOutput w target).name (target.add (intMultiple w fullTurn)).name
      rw [neg]
      unfold sheetOutput
      rw [ite_eq_right (by decide : ¬ (-1 : Int) = 1), ite_eq_left (rfl : (-1 : Int) = -1)]
      exact insert fullTurn.neg (intMultiple (-1) fullTurn)
        (Coherent.Additive.Multiple.intMultiple_neg_one fullTurn).symm
    · have zero : w = 0 := (RayCocycle.rayCocycle_values u v).elim id (fun h =>
        h.elim (fun eq => False.elim (pos eq)) (fun eq => False.elim (neg eq)))
      change NamedEquivalent (sheetOutput w target).name (target.add (intMultiple w fullTurn)).name
      rw [zero]
      exact (Arithmetic.Add.coherentAdd_zero_right target).symm

/-- Express an individual product certificate using the signed integer convention for a longer word. -/
def ProductLaw.turns {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} (law : ProductLaw u v hu hv) :
    TurnLaw ((chart u hu).output.add (chart v hv).output) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output
      (rayCocycle u v) :=
  BitLaw.ofEquivalent (law.equivalent.trans (ray_shift u v _))

/-- Recover the original three-way sheet output from its signed integer certificate. -/
def ProductLaw.ofTurns {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0}
    (law : TurnLaw ((chart u hu).output.add (chart v hv).output) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output
      (rayCocycle u v)) : ProductLaw u v hu hv :=
  BitLaw.ofEquivalent (law.equivalent.trans (ray_shift u v _).symm)

/-- Extend a partially accumulated log sum by one factor, retaining its previous turns and the new ray cocycle. -/
def TurnLaw.append {u v : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} {source : CoherentNamed} {i : Int}
    (first : TurnLaw source (chart u hu).output i) (product : ProductLaw u v hu hv) :
    TurnLaw (source.add (chart v hv).output) (chart (u * v) (Canonical.mul_ne_zero hu hv)).output
      (i + rayCocycle u v) := by
  have unchanged : TurnLaw (chart v hv).output (chart v hv).output 0 := TurnLaw.ofEquivalent (NamedEquivalent.refl _)
  have grouped := TurnLaw.add first unchanged
  rw [Int.add_zero] at grouped
  exact TurnLaw.compose grouped product.turns

/-- Three sides of a triple-product identity determine the fourth, with the exact rational ray cocycle.

The left-associated sum keeps the two original corrections. Reversing the inner right product removes
its correction, and exact cocycle associativity identifies the remaining count. -/
def ProductLaw.assoc_right {u v t : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} {ht : t ≠ 0}
    (first : ProductLaw u v hu hv) (whole : ProductLaw (u * v) t (Canonical.mul_ne_zero hu hv) ht)
    (inner : ProductLaw v t hv ht) : ProductLaw u (v * t) hu (Canonical.mul_ne_zero hv ht) := by
  let x := (chart u hu).output
  let y := (chart v hv).output
  let z := (chart t ht).output
  let a := rayCocycle u v
  let b := rayCocycle (u * v) t
  let c := rayCocycle v t
  have unchanged : TurnLaw x x 0 := TurnLaw.ofEquivalent (NamedEquivalent.refl _)
  have expand := TurnLaw.add unchanged (TurnLaw.reverse inner.turns)
  have regroup : TurnLaw (x.add (y.add z)) ((x.add y).add z) 0 :=
    TurnLaw.ofEquivalent (Arithmetic.Add.coherentAdd_assoc x y z).symm
  have left := TurnLaw.append first.turns whole
  have collect := TurnLaw.compose expand (TurnLaw.compose regroup left)
  have balance : (0 + -c) + (0 + (a + b)) = rayCocycle u (v * t) := by
    have cocycle := RayCocycle.rayCocycle_assoc hu hv ht
    change a + b = c + rayCocycle u (v * t) at cocycle
    omega0
  rw [balance, output_congr (Basic.mul_assoc u v t) _
    (Canonical.mul_ne_zero hu (Canonical.mul_ne_zero hv ht))] at collect
  exact ProductLaw.ofTurns collect

/-- Extend a product from two ray representatives to their product with any previously certified multiplier. -/
def ProductLaw.mul_left {u v k : Canonical} {hu : u ≠ 0} {hv : v ≠ 0} {hk : k ≠ 0}
    (law : ProductLaw u v hu hv)
    (factor : ProductLaw k u hk hu) (combined : ProductLaw k (u * v) hk (Canonical.mul_ne_zero hu hv)) :
    ProductLaw (k * u) v (Canonical.mul_ne_zero hk hu) hv := by
  have pair : ProductLaw v u hv hu := law.comm
  have total : ProductLaw (v * u) k (Canonical.mul_ne_zero hv hu) hk :=
    ProductLaw.castLeft (Basic.mul_comm u v) combined.comm
  have reassociated := ProductLaw.assoc_right pair total factor.comm
  exact ProductLaw.castLeft (Basic.mul_comm u k) reassociated.comm

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
