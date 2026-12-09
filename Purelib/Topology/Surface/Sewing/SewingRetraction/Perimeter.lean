module

public import Purelib.Topology.Surface.Sewing.SewingRetraction
public import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-! # Signed readings and cancellation on an original perimeter -/

public section

namespace Purelib.Topology.Surface.Sewing.SewingRetraction

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Stokes (OrientedEdge)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Antisymmetry of a Gaussian reading forces its value on the same zero input twice to vanish. -/
theorem stationary_zero (observe : Canonical × Canonical → Canonical)
    (anti : ∀ pair, observe pair.swap = -observe pair) : observe (0, 0) = 0 := by
  let value := observe (0, 0)
  let half : Canonical := ⟨(1 / 2 : Rational), 0⟩
  have halfRead : half + half = 1 := by decide
  have reflected : value = -value := anti (0, 0)
  have doubleZero : value + value = 0 :=
    (congrArg (· + value) reflected).trans (Canonical.neg_add_cancel value)
  calc
    value = (half + half) * value :=
      ((congrArg (· * value) halfRead).trans (Gaussian.Basic.one_mul value)).symm
    _ = half * (value + value) := by ring1
    _ = 0 := (congrArg (half * ·) doubleZero).trans (Gaussian.Basic.mul_zero half)

/-- Summing the displayed stationary corners preserves their exact zero value. -/
theorem stationary_word {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount}
    (value : OrientedEdge vertexCount → Canonical) (corners : List (Corner owner))
    (vanishes : ∀ corner ∈ corners, value corner.edge = 0) :
    wordValue value (corners.map Corner.edge) = 0 := by
  induction corners with
  | nil => rfl
  | cons head tail ih =>
      exact (congrArg₂ (· + ·) (vanishes head List.mem_cons_self)
        (ih (fun corner member => vanishes corner (List.mem_cons_of_mem head member)))).trans
          (Canonical.zero_add 0)

/-- Compose scalar readings along their original nonempty finite ordinal. -/
theorem sum_open_transport {count : Nat} (positive : 0 < count)
    (near following current far correction : Fin count → Canonical)
    (tile : ∀ edge, near edge + following edge = -current edge + far edge + correction edge)
    (adjacent : ∀ first last, first.val + 1 = last.val → following first = -current last) :
    sumFin near + following ⟨count - 1, Nat.sub_lt positive (Nat.zero_lt_succ 0)⟩ =
      -current ⟨0, positive⟩ + sumFin far + sumFin correction := by
  cases count with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ width =>
      change sumFin near + following (Fin.last width) = -current 0 + sumFin far + sumFin correction
      let headFollowing := fun edge : Fin width => following edge.castSucc
      let tailCurrent := fun edge : Fin width => current edge.succ
      have splitFollowing : sumFin following = sumFin headFollowing + following (Fin.last width) := by
        have lastTerm : sumFin (fun i : Fin 1 => following (Fin.natAdd width i)) = following (Fin.last width) :=
          (sumFin_succ (fun i : Fin 1 => following (Fin.natAdd width i))).trans (Gaussian.Basic.add_zero _)
        exact (sumFin_split (left := width) (right := 1) following).trans
          (congrArg (sumFin headFollowing + ·) lastTerm)
      have splitCurrent : sumFin current = current 0 + sumFin tailCurrent := sumFin_succ current
      have canceled : sumFin headFollowing = -sumFin tailCurrent :=
        (sumFin_congr (fun i : Fin width => adjacent i.castSucc i.succ rfl)).trans (sumFin_neg tailCurrent)
      have total : sumFin near + sumFin following = -sumFin current + sumFin far + sumFin correction := by
        refine (sumFin_add near following).symm.trans ((sumFin_congr tile).trans ?_)
        exact (sumFin_add (fun i => -current i + far i) correction).trans
          (congrArg (· + sumFin correction)
            ((sumFin_add (fun i => -current i) far).trans (congrArg (· + sumFin far) (sumFin_neg current))))
      have reduced : sumFin near + (-sumFin tailCurrent + following (Fin.last width)) =
          -(current 0 + sumFin tailCurrent) + sumFin far + sumFin correction := by
        rewrite [splitFollowing, canceled, splitCurrent] at total
        exact total
      calc
        sumFin near + following (Fin.last width) =
            (sumFin near + (-sumFin tailCurrent + following (Fin.last width))) + sumFin tailCurrent := by ring1
        _ = -(current 0 + sumFin tailCurrent) + sumFin far + sumFin correction + sumFin tailCurrent :=
          congrArg (· + sumFin tailCurrent) reduced
        _ = -current 0 + sumFin far + sumFin correction := by ring1

/-- Sum directed corrections around the cyclic bounded index under the actual successor reindexing. -/
theorem sum_orbit_transport {count : Nat} (positive : 0 < count)
    (near following current far faces : Fin count → Canonical)
    (tile : ∀ source, near source + following source = -current source + far source + faces source)
    (seam : ∀ source, following source = -current (Successor.cyclicSuccessor positive source)) :
    sumFin near = sumFin far + sumFin faces := by
  let successor := Successor.bijection positive
  have canceled : sumFin following = -sumFin current :=
    (sumFin_congr seam).trans
      ((sumFin_neg (fun source => current (successor.forward source))).trans
        (congrArg (fun value : Canonical => -value) (sumFin_bijection successor current)))
  have total : sumFin near + sumFin following = -sumFin current + sumFin far + sumFin faces := by
    refine (sumFin_add near following).symm.trans ((sumFin_congr tile).trans ?_)
    exact (sumFin_add (fun source => -current source + far source) faces).trans
      (congrArg (· + sumFin faces)
        ((sumFin_add (fun source => -current source) far).trans
          (congrArg (· + sumFin far) (sumFin_neg current))))
  calc
    sumFin near = (sumFin near + sumFin following) + sumFin current := by
      rewrite [canceled]
      ring1
    _ = (-sumFin current + sumFin far + sumFin faces) + sumFin current :=
      congrArg (· + sumFin current) total
    _ = sumFin far + sumFin faces := by ring1

end Purelib.Topology.Surface.Sewing.SewingRetraction
