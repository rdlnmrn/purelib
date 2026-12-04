module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Incidence
import Purelib.Tactic.Ring

/-! # Projected seam intervals on the actual paired target mesh edges -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {proposal : MeshProposal right.flat.source}

namespace TargetSeam

/-- The candidate interval reads the first and last rows at the head of the indicated target edge. -/
@[expose] public def clocks (first last : Fin 3 → Rational) (edge : Fin 3) : Rational × Rational :=
  (first (Corner.nextPosition edge), last (Corner.nextPosition edge))

/-- The two oriented boundary occurrences agree on a nonempty interval of one genuine target mate.

The first two rows use the forward target clock, and the other two rows are
in the opposite occurrence's order. Closed endpoint clocks are allowed.
-/
@[expose] public def Fits (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (firstOpen firstClose lastOpen lastClose : Fin 3 → Rational) (first last : Fin 3) : Prop :=
  let span := clocks firstOpen firstClose first
  mesh.manifold.incidence.mate ⟨firstFace, first⟩ = some ⟨lastFace, last⟩ ∧
    0 ≤ span.1 ∧ span.1 < span.2 ∧ span.2 ≤ 1 ∧
    (∀ slot, firstOpen slot = edgeWeights first span.1 slot) ∧
    (∀ slot, firstClose slot = edgeWeights first span.2 slot) ∧
    (∀ slot, lastOpen slot = edgeWeights last (1 - span.2) slot) ∧
    (∀ slot, lastClose slot = edgeWeights last (1 - span.1) slot)

/-- Decide the exact original mate, strict ordered interval, and four endpoint rows. -/
private def fitsDecidable (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (firstOpen firstClose lastOpen lastClose : Fin 3 → Rational) (first last : Fin 3) :
    Decidable (Fits mesh firstFace lastFace firstOpen firstClose lastOpen lastClose first last) := by
  unfold Fits
  infer_instance

set_option genInjectivity false in
/-- A retained interval of the actual target pair with all four original endpoint rows certified. -/
public structure Interval (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (firstOpen firstClose lastOpen lastClose : Fin 3 → Rational) where
  /-- The original first-face directed edge position. -/
  first : Fin 3
  /-- The original last-face directed edge position. -/
  last : Fin 3
  /-- The original pair and endpoint checks hold at the indicated positions. -/
  fits : Fits mesh firstFace lastFace firstOpen firstClose lastOpen lastClose first last

set_option genInjectivity false in
/-- Exhaust the original directed slot pairs, keeping the exact witnesses or failed condition for every pair. -/
public inductive Outcome (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (firstOpen firstClose lastOpen lastClose : Fin 3 → Rational) where
  /-- The original endpoint rows form one positively oriented interval on the indicated mate. -/
  | matched (interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose)
  /-- No original target mate satisfies the complete interval and endpoint tests. -/
  | unresolved (missing : ∀ first last,
      ¬ Fits mesh firstFace lastFace firstOpen firstClose lastOpen lastClose first last)

/-- Find a true mate and exact clock interval among the original target face edge occurrences. -/
public def inspect (mesh : SectionMesh proposal) (firstFace lastFace : Fin right.flat.faceCount)
    (firstOpen firstClose lastOpen lastClose : Fin 3 → Rational) :
    Outcome mesh firstFace lastFace firstOpen firstClose lastOpen lastClose := by
  let test := Fits mesh firstFace lastFace firstOpen firstClose lastOpen lastClose
  letI : ∀ first last, Decidable (test first last) := fun first last =>
    fitsDecidable mesh firstFace lastFace firstOpen firstClose lastOpen lastClose first last
  match Check.check (fun pair : Fin (3 * 3) => ¬ test (divNat pair) (modNat pair)) with
  | .valid missing =>
    refine .unresolved (fun first last => ?_)
    have found := missing (Fin.mkDivMod first last)
    rwa [divNat_mkDivMod, modNat_mkDivMod] at found
  | .invalid pair rejected =>
    if fitted : test (divNat pair) (modNat pair) then
      exact .matched ⟨divNat pair, modNat pair, fitted⟩
    else
      exact (rejected fitted).elim

/-- Interpolate the two exact original endpoint rows. -/
@[expose] public def interpolate (first last : Fin 3 → Rational) (time : Rational) (slot : Fin 3) : Rational :=
  (1 - time) * first slot + time * last slot

/-- Interpolating two original directed-edge rows interpolates their edge clocks. -/
private theorem edgeWeights_interpolate (edge : Fin 3) (first last time : Rational) (slot : Fin 3) :
    interpolate (edgeWeights edge first) (edgeWeights edge last) time slot =
      edgeWeights edge ((1 - time) * first + time * last) slot := by
  unfold interpolate
  rw [edgeWeights_apply, edgeWeights_apply, edgeWeights_apply]
  by_cases atStart : slot = edge
  · have notEnd : slot ≠ Corner.nextPosition edge := atStart ▸ (Corner.next_position_ne edge).symm
    rw [ite_eq_left atStart, ite_eq_left atStart, ite_eq_left atStart,
      ite_eq_right notEnd, ite_eq_right notEnd, ite_eq_right notEnd]
    ring1
  · rw [ite_eq_right atStart, ite_eq_right atStart, ite_eq_right atStart]
    by_cases atEnd : slot = Corner.nextPosition edge
    · rw [ite_eq_left atEnd, ite_eq_left atEnd, ite_eq_left atEnd]
      ring1
    · rw [ite_eq_right atEnd, ite_eq_right atEnd, ite_eq_right atEnd]
      ring1

namespace Interval

variable {mesh : SectionMesh proposal} {firstFace lastFace : Fin right.flat.faceCount}
  {firstOpen firstClose lastOpen lastClose : Fin 3 → Rational}

/-- The original target edge clock at the given parameter of this retained interval. -/
@[expose] public def time (interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose)
    (parameter : Rational) : Rational :=
  let span := clocks firstOpen firstClose interval.first
  (1 - parameter) * span.1 + parameter * span.2

/-- Both original endpoint interpolations read the same point on the genuine target mate. -/
public theorem point_eq (interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose)
    (parameter : Rational) :
    right.linearPosition firstFace (interpolate firstOpen firstClose parameter) =
      right.linearPosition lastFace (interpolate lastOpen lastClose (1 - parameter)) := by
  let span := clocks firstOpen firstClose interval.first
  have fit := interval.fits
  have firstRow (slot : Fin 3) : interpolate firstOpen firstClose parameter slot =
      edgeWeights interval.first (interval.time parameter) slot := by
    unfold interpolate
    rw [fit.2.2.2.2.1 slot, fit.2.2.2.2.2.1 slot]
    exact edgeWeights_interpolate interval.first span.1 span.2 parameter slot
  have lastRow (slot : Fin 3) : interpolate lastOpen lastClose (1 - parameter) slot =
      edgeWeights interval.last (1 - interval.time parameter) slot := by
    unfold interpolate
    rw [fit.2.2.2.2.2.2.1 slot, fit.2.2.2.2.2.2.2 slot]
    have clock : (1 - (1 - parameter)) * (1 - span.2) + (1 - parameter) * (1 - span.1) =
        1 - interval.time parameter := by
      change _ = 1 - ((1 - parameter) * span.1 + parameter * span.2)
      ring1
    exact (edgeWeights_interpolate interval.last (1 - span.2) (1 - span.1) (1 - parameter) slot).trans
      (congrArg (fun value => edgeWeights interval.last value slot) clock)
  exact (FaceSupport.edge_position right firstFace interval.first (interval.time parameter) firstRow).trans
    ((right.linearPosition_mate mesh ⟨firstFace, interval.first⟩ ⟨lastFace, interval.last⟩
      fit.1 (interval.time parameter)).trans
      (FaceSupport.edge_position right lastFace interval.last (1 - interval.time parameter) lastRow).symm)

end Interval
end TargetSeam
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
