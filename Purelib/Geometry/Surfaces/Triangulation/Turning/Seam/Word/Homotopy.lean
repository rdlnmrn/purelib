module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word.Chain
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual finite seam-word retrace homotopies

The relation records only equal original words, finite composition and actual
route/reverse retrace cancellation. Its context and reversal operations retain
ordered original occurrences and endpoints. Matrix, chain and independently
scanned angular invariance follow from those constructors; none is admission.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace FaceWord

variable {α : Sort u} {tag : α} {cellCount : Nat}
  {face : Fin cellCount → Bool → Fin faceCount}

/-- Read the signed coefficient of one same original bounded cell in the actual ordered boundary word. -/
@[expose] def coefficient (index : Fin cellCount) :
    {first last : Fin faceCount} → FaceWord tag face first last → Int
  | _, _, .nil _ => 0
  | _, _, .cons cell reversed tail =>
      (if cell = index then if reversed then -1 else 1 else 0) + coefficient index tail

/-- Concatenating actual original words adds their same original cell coefficients. -/
theorem coefficient_append (index : Fin cellCount) {first middle last : Fin faceCount}
    (left : FaceWord tag face first middle) (right : FaceWord tag face middle last) :
    (left.append right).coefficient index = left.coefficient index + right.coefficient index := by
  induction left with
  | nil face => change right.coefficient index = 0 + right.coefficient index; ring1
  | cons cell reversed tail retained =>
    change (if cell = index then if reversed then -1 else 1 else 0) +
      (tail.append right).coefficient index = _
    rewrite [retained]
    change (if cell = index then if reversed then -1 else 1 else 0) +
      (tail.coefficient index + right.coefficient index) =
      ((if cell = index then if reversed then -1 else 1 else 0) + tail.coefficient index) + right.coefficient index
    ring1

/-- Reversing an actual original word negates each of its same original signed cell coefficients. -/
theorem coefficient_reverse (index : Fin cellCount) {first last : Fin faceCount}
    (word : FaceWord tag face first last) : word.reverse.coefficient index = -word.coefficient index := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
    cases reversed
    · change (tail.reverse.append (.cons cell true (.nil _))).coefficient index = _
      rewrite [coefficient_append, retained]
      dsimp only [coefficient]
      by_cases same : cell = index
      · rewrite [ite_eq_left same, ite_eq_left same]
        change -tail.coefficient index + (-1 + 0) = -(1 + tail.coefficient index)
        ring1
      · rewrite [ite_eq_right same, ite_eq_right same]
        ring1
    · change (tail.reverse.append (.cons cell false (.nil _))).coefficient index = _
      rewrite [coefficient_append, retained]
      dsimp only [coefficient]
      by_cases same : cell = index
      · rewrite [ite_eq_left same, ite_eq_left same]
        change -tail.coefficient index + (1 + 0) = -(-1 + tail.coefficient index)
        ring1
      · rewrite [ite_eq_right same, ite_eq_right same]
        ring1

set_option genInjectivity false in
/-- A finite retrace homotopy retains its exact ordered original endpoint-indexed boundary words. -/
inductive Homotopy : {first last : Fin faceCount} →
    FaceWord tag face first last → FaceWord tag face first last → Type where
  /-- The same actual original word needs no elementary change. -/
  | refl {first last : Fin faceCount} (word : FaceWord tag face first last) : Homotopy word word
  /-- Reverse the direction of the same original finite word relation. -/
  | symm {first last : Fin faceCount} {left right : FaceWord tag face first last}
      (original : Homotopy left right) : Homotopy right left
  /-- Compose actual finite relations at the same retained intermediate original word. -/
  | trans {first last : Fin faceCount} {left middle right : FaceWord tag face first last}
      (before : Homotopy left middle) (after : Homotopy middle right) : Homotopy left right
  /-- Concatenate two actual word relations at their same original intermediate face. -/
  | append {first middle last : Fin faceCount} {left otherLeft : FaceWord tag face first middle}
      {right otherRight : FaceWord tag face middle last} (before : Homotopy left otherLeft)
      (after : Homotopy right otherRight) : Homotopy (left.append right) (otherLeft.append otherRight)
  /-- Reverse all original ordered occurrences on both sides of the same actual relation. -/
  | reverse {first last : Fin faceCount} {left right : FaceWord tag face first last}
      (original : Homotopy left right) : Homotopy left.reverse right.reverse
  /-- Remove the actual supplied original route followed by its exact ordered reversal. -/
  | cancel {first last : Fin faceCount} (route : FaceWord tag face first last) :
      Homotopy (route.append route.reverse) (.nil first)

constructive_injectivity Homotopy

namespace Homotopy

/-- Adopt literal equality of the same original words without changing any occurrence or endpoint. -/
@[expose] def of_eq {first last : Fin faceCount} {left right : FaceWord tag face first last} (same : left = right) :
    Homotopy left right := by
  cases same
  exact .refl left

/-- Actual retrace derivations preserve the signed coefficient of each original cell. -/
theorem coefficient_eq {first last : Fin faceCount} {left right : FaceWord tag face first last}
    (original : Homotopy left right) (index : Fin cellCount) :
    left.coefficient index = right.coefficient index := by
  induction original with
  | refl word => rfl
  | symm original retained => exact retained.symm
  | trans before after before_eq after_eq => exact before_eq.trans after_eq
  | append before after before_eq after_eq =>
      exact (FaceWord.coefficient_append index _ _).trans
        ((congrArg₂ (fun left right : Int => left + right) before_eq after_eq).trans
          (FaceWord.coefficient_append index _ _).symm)
  | reverse original retained =>
      exact (FaceWord.coefficient_reverse index _).trans
        ((congrArg (fun value : Int => -value) retained).trans (FaceWord.coefficient_reverse index _).symm)
  | cancel route =>
      rewrite [FaceWord.coefficient_append, FaceWord.coefficient_reverse]
      change _ = 0
      ring1

/-- Retain an actual word relation between its same ordered original entering and exiting context words. -/
@[expose] def inContext {first middle next last : Fin faceCount} {left right : FaceWord tag face middle next}
    (before : FaceWord tag face first middle) (after : FaceWord tag face next last) (original : Homotopy left right) :
    Homotopy (before.append (left.append after)) (before.append (right.append after)) :=
  .append (.refl before) (.append original (.refl after))

/-- Base the same actual closed-word relation along an original route and its exact ordered return word. -/
@[expose] def whisker {first last : Fin faceCount} (route : FaceWord tag face first last)
    {left right : FaceWord tag face last last} (original : Homotopy left right) :
    Homotopy (route.append (left.append route.reverse)) (route.append (right.append route.reverse)) :=
  original.inContext route route.reverse

/-- A cyclically rotated original loop returns to its original word after cancelling the actual final route retrace. -/
@[expose] def conjugate_rotation {first middle : Fin faceCount} (left : FaceWord tag face first middle)
    (right : FaceWord tag face middle first) :
    Homotopy (left.append ((right.append left).append left.reverse)) (left.append right) :=
  let regrouped := (congrArg (FaceWord.append left) (FaceWord.append_assoc right left left.reverse)).trans
    (FaceWord.append_assoc left right (left.append left.reverse)).symm
  (of_eq regrouped).trans ((Homotopy.append (.refl (left.append right)) (.cancel left)).trans
    (of_eq (FaceWord.append_nil (left.append right))))

/-- Remove the same actual route and its reverse between retained original entering and exiting words. -/
@[expose] def cancel_between {first entry exit last : Fin faceCount} (before : FaceWord tag face first entry)
    (route : FaceWord tag face entry exit) (after : FaceWord tag face entry last) :
    Homotopy (before.append (route.append (route.reverse.append after))) (before.append after) :=
  (of_eq (congrArg (FaceWord.append before) (FaceWord.append_assoc route route.reverse after).symm)).trans
    ((Homotopy.cancel route).inContext before after)

/-- An actual reversed route followed by its original forward route cancels before the retained remaining word. -/
@[expose] def cancel_reverse {first middle last : Fin faceCount} (route : FaceWord tag face first middle)
    (rest : FaceWord tag face middle last) : Homotopy (route.reverse.append (route.append rest)) rest :=
  let returned := congrArg
    (fun returning : FaceWord tag face first middle => route.reverse.append (returning.append rest))
    (FaceWord.reverse_reverse route)
  (of_eq returned.symm).trans (cancel_between (.nil middle) route.reverse rest)

/-- Two based original route words join by cancelling their exact shared entering-and-returning route. -/
@[expose] def join_routes {first middle last left right next : Fin faceCount}
    (enter : FaceWord tag face first left) (shared : FaceWord tag face middle right)
    (leave : FaceWord tag face last next)
    (before : FaceWord tag face left right) (after : FaceWord tag face right next) :
    Homotopy
      ((enter.append (before.append shared.reverse)).append (shared.append (after.append leave.reverse)))
      (enter.append ((before.append after).append leave.reverse)) := by
  let rest := after.append leave.reverse
  let initial := enter.append before
  have regrouped :
      (enter.append (before.append shared.reverse)).append (shared.append rest) =
        initial.append (shared.reverse.append (shared.append rest)) :=
    (congrArg (fun initial => initial.append (shared.append rest))
      (FaceWord.append_assoc enter before shared.reverse).symm).trans
      (FaceWord.append_assoc initial shared.reverse (shared.append rest))
  have cancelled := (cancel_between initial shared.reverse rest)
  have returned := congrArg (fun returning => initial.append (shared.reverse.append (returning.append rest)))
    (FaceWord.reverse_reverse shared)
  exact (of_eq regrouped).trans ((of_eq returned.symm).trans (cancelled.trans
    (of_eq ((FaceWord.append_assoc enter before rest).trans
      (congrArg (FaceWord.append enter) (FaceWord.append_assoc before after leave.reverse).symm)))))

/-- Attaching a reversed route-pair boundary replaces its old segment by its actual same-endpoint new segment. -/
@[expose] def exchange {base first last : Fin faceCount} (enter : FaceWord tag face base first)
    (old new : FaceWord tag face first last) (leave : FaceWord tag face last base) :
    Homotopy
      ((enter.append ((old.append new.reverse).reverse.append enter.reverse)).append
        (enter.append (old.append leave)))
      (enter.append (new.append leave)) := by
  let cell := (old.append new.reverse).reverse
  let rest := old.append leave
  let initial := enter.append cell
  have regrouped : (enter.append (cell.append enter.reverse)).append (enter.append rest) =
      initial.append (enter.reverse.append (enter.append rest)) :=
    (congrArg (fun beginning => beginning.append (enter.append rest))
      (FaceWord.append_assoc enter cell enter.reverse).symm).trans
        (FaceWord.append_assoc initial enter.reverse (enter.append rest))
  have cell_eq : cell = new.append old.reverse :=
    (FaceWord.reverse_append old new.reverse).trans
      (congrArg (fun returning => returning.append old.reverse) (FaceWord.reverse_reverse new))
  have second : initial.append rest = (enter.append new).append (old.reverse.append (old.append leave)) :=
    (congrArg (fun boundary => (enter.append boundary).append rest) cell_eq).trans
      ((congrArg (fun beginning => beginning.append rest) (FaceWord.append_assoc enter new old.reverse).symm).trans
        (FaceWord.append_assoc (enter.append new) old.reverse rest))
  exact (of_eq regrouped).trans
    ((Homotopy.append (.refl initial) (cancel_reverse enter rest)).trans
      ((of_eq second).trans
        ((Homotopy.append (.refl (enter.append new)) (cancel_reverse old leave)).trans
          (of_eq (FaceWord.append_assoc enter new leave)))))

end Homotopy

end FaceWord

namespace Word

/-- Restore concatenated shared words as the concatenation of their original manifold words. -/
theorem ofFaceWord_append {first middle last : Fin faceCount}
    (left : FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face)
      first middle)
    (right : FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face)
      middle last) :
    ofFaceWord (left.append right) = (ofFaceWord left).append (ofFaceWord right) := by
  apply Word.ext_crossings
  have same := (toFaceWord_crossings (ofFaceWord (left.append right))).symm.trans
    (congrArg FaceWord.crossings (toFaceWord_ofFaceWord (left.append right)))
  have other := (toFaceWord_crossings ((ofFaceWord left).append (ofFaceWord right))).symm.trans
    ((congrArg FaceWord.crossings (toFaceWord_append _ _)).trans
      (congrArg₂ (fun l r => (l.append r).crossings)
        (toFaceWord_ofFaceWord left) (toFaceWord_ofFaceWord right)))
  exact same.trans other.symm

/-- Restoring the shared reversal reverses the same original manifold word. -/
theorem ofFaceWord_reverse {first last : Fin faceCount}
    (word : FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face)
      first last) : ofFaceWord word.reverse = (ofFaceWord word).reverse := by
  apply Word.ext_crossings
  have same := (toFaceWord_crossings (ofFaceWord word.reverse)).symm.trans
    (congrArg FaceWord.crossings (toFaceWord_ofFaceWord word.reverse))
  have other := (toFaceWord_crossings (ofFaceWord word).reverse).symm.trans
    ((congrArg FaceWord.crossings (toFaceWord_reverse _)).trans
      (congrArg (fun w => w.reverse.crossings) (toFaceWord_ofFaceWord word)))
  exact same.trans other.symm

/-- The shared face-word view reads the same signed coefficient as the original manifold word. -/
theorem coefficient_toFaceWord (index : Fin owner.internalEdges.length) {first last : Fin faceCount}
    (word : Word common first last) : word.toFaceWord.coefficient index = word.coefficient index := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      change (if cell = index then if reversed then -1 else 1 else 0) + tail.toFaceWord.coefficient index =
        (if cell = index then if reversed then -1 else 1 else 0) + tail.coefficient index
      exact congrArg (fun value : Int => (if cell = index then if reversed then -1 else 1 else 0) + value) retained

set_option genInjectivity false in
/-- An actual manifold word relation carried by its shared endpoint-indexed face words. -/
structure Homotopy {first last : Fin faceCount} (left right : Word common first last) where
  /-- The shared relation retains the same original words and retrace constructors. -/
  shared : FaceWord.Homotopy left.toFaceWord right.toFaceWord

constructive_injectivity Homotopy

namespace Homotopy

/-- The same actual original word needs no elementary change. -/
@[expose] def refl {first last : Fin faceCount} (word : Word common first last) : Homotopy word word :=
  ⟨.refl word.toFaceWord⟩

/-- Reverse the direction of an actual finite relation. -/
@[expose] def symm {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) : Homotopy right left := ⟨.symm original.shared⟩

/-- Compose relations at their retained intermediate original word. -/
@[expose] def trans {first last : Fin faceCount} {left middle right : Word common first last}
    (before : Homotopy left middle) (after : Homotopy middle right) : Homotopy left right :=
  ⟨.trans before.shared after.shared⟩

/-- Concatenate actual relations at their original intermediate face. -/
@[expose] def append {first middle last : Fin faceCount} {left otherLeft : Word common first middle}
    {right otherRight : Word common middle last} (before : Homotopy left otherLeft)
    (after : Homotopy right otherRight) : Homotopy (left.append right) (otherLeft.append otherRight) :=
  ⟨(FaceWord.Homotopy.of_eq (Word.toFaceWord_append _ _)).trans
    ((FaceWord.Homotopy.append before.shared after.shared).trans
      (FaceWord.Homotopy.of_eq (Word.toFaceWord_append _ _).symm))⟩

/-- Reverse the original ordered occurrences on both sides of a relation. -/
@[expose] def reverse {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) : Homotopy left.reverse right.reverse :=
  ⟨(FaceWord.Homotopy.of_eq (Word.toFaceWord_reverse _)).trans
    ((FaceWord.Homotopy.reverse original.shared).trans (FaceWord.Homotopy.of_eq (Word.toFaceWord_reverse _).symm))⟩

/-- Cancel the supplied original route followed by its actual ordered reversal. -/
@[expose] def cancel {first last : Fin faceCount} (route : Word common first last) :
    Homotopy (route.append route.reverse) (.nil first) :=
  ⟨(FaceWord.Homotopy.of_eq ((Word.toFaceWord_append route route.reverse).trans
    (congrArg (FaceWord.append route.toFaceWord) (Word.toFaceWord_reverse route)))).trans
      (.cancel route.toFaceWord)⟩

/-- Adopt literal equality of the same original words. -/
@[expose] def of_eq {first last : Fin faceCount} {left right : Word common first last} (same : left = right) :
    Homotopy left right := by
  cases same
  exact refl left

/-- View the same derivation on the shared endpoint-indexed face words. -/
def toFaceWord {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) : FaceWord.Homotopy left.toFaceWord right.toFaceWord := original.shared

/-- Restore a shared derivation at the same original manifold word indices. -/
@[expose] def ofFaceWord {first last : Fin faceCount}
    {left right : FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face)
      first last} (original : FaceWord.Homotopy left right) :
    Homotopy (Word.ofFaceWord left) (Word.ofFaceWord right) :=
  ⟨(FaceWord.Homotopy.of_eq (Word.toFaceWord_ofFaceWord left)).trans
    (original.trans (FaceWord.Homotopy.of_eq (Word.toFaceWord_ofFaceWord right).symm))⟩

/-- Eliminate a shared relation while retaining the original manifold-word indices.

The cases receive the actual original words, and cancellation receives the
same route and reversal. No matrix or coefficient equality constructs a case.
-/
@[expose] def induction {P : {first last : Fin faceCount} → Word common first last → Word common first last → Sort v}
    (reflCase : ∀ {first last} (word : Word common first last), P word word)
    (symmCase : ∀ {first last} {left right : Word common first last}, P left right → P right left)
    (transCase : ∀ {first last} {left middle right : Word common first last},
      P left middle → P middle right → P left right)
    (appendCase : ∀ {first middle last} {left otherLeft : Word common first middle}
      {right otherRight : Word common middle last}, P left otherLeft → P right otherRight →
        P (left.append right) (otherLeft.append otherRight))
    (reverseCase : ∀ {first last} {left right : Word common first last},
      P left right → P left.reverse right.reverse)
    (cancelCase : ∀ {first last} (route : Word common first last), P (route.append route.reverse) (.nil first))
    {first last : Fin faceCount} {left right : Word common first last} (original : Homotopy left right) :
    P left right := by
  let castP : ∀ {first last} {a b c d : Word common first last}, a = c → b = d → P a b → P c d :=
    fun h k value => h ▸ k ▸ value
  let rec go : ∀ {first last} {a b : FaceWord common
      (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face) first last},
      FaceWord.Homotopy a b → P (Word.ofFaceWord a) (Word.ofFaceWord b)
    | _, _, _, _, .refl word => reflCase (Word.ofFaceWord word)
    | _, _, _, _, .symm h => symmCase (go h)
    | _, _, _, _, .trans h k => transCase (go h) (go k)
    | _, _, _, _, .append (left := a) (otherLeft := b) (right := c) (otherRight := d) h k =>
        castP (ofFaceWord_append a c).symm (ofFaceWord_append b d).symm (appendCase (go h) (go k))
    | _, _, _, _, .reverse (left := a) (right := b) h =>
        castP (ofFaceWord_reverse a).symm (ofFaceWord_reverse b).symm (reverseCase (go h))
    | _, _, _, _, .cancel route =>
        castP ((ofFaceWord_append route route.reverse).trans
          (congrArg (Word.append (Word.ofFaceWord route)) (ofFaceWord_reverse route))).symm rfl
            (cancelCase (Word.ofFaceWord route))
  exact castP (ofFaceWord_toFaceWord left) (ofFaceWord_toFaceWord right) (go original.shared)

/-- Retain an actual word relation between its same ordered original entering and exiting context words. -/
@[expose] def inContext {first middle next last : Fin faceCount} {left right : Word common middle next}
    (before : Word common first middle) (after : Word common next last) (original : Homotopy left right) :
    Homotopy (before.append (left.append after)) (before.append (right.append after)) :=
  .append (.refl before) (.append original (.refl after))

/-- Base the same actual closed-word relation along an original route and its exact ordered return word. -/
@[expose] def whisker {first last : Fin faceCount} (route : Word common first last)
    {left right : Word common last last} (original : Homotopy left right) :
    Homotopy (route.append (left.append route.reverse)) (route.append (right.append route.reverse)) :=
  original.inContext route route.reverse

/-- A cyclically rotated original loop returns to its original word after cancelling the actual final route retrace. -/
@[expose] def conjugate_rotation {first middle : Fin faceCount} (left : Word common first middle)
    (right : Word common middle first) :
    Homotopy (left.append ((right.append left).append left.reverse)) (left.append right) :=
  let regrouped := (congrArg (Word.append left) (Word.append_assoc right left left.reverse)).trans
    (Word.append_assoc left right (left.append left.reverse)).symm
  (of_eq regrouped).trans ((Homotopy.append (.refl (left.append right)) (.cancel left)).trans
    (of_eq (Word.append_nil (left.append right))))

/-- Remove the same actual route and its reverse between retained original entering and exiting words. -/
@[expose] def cancel_between {first entry exit last : Fin faceCount} (before : Word common first entry)
    (route : Word common entry exit) (after : Word common entry last) :
    Homotopy (before.append (route.append (route.reverse.append after))) (before.append after) :=
  (of_eq (congrArg (Word.append before) (Word.append_assoc route route.reverse after).symm)).trans
    ((Homotopy.cancel route).inContext before after)

/-- An actual reversed route followed by its original forward route cancels before the retained remaining word. -/
@[expose] def cancel_reverse {first middle last : Fin faceCount} (route : Word common first middle)
    (rest : Word common middle last) : Homotopy (route.reverse.append (route.append rest)) rest :=
  let returned := congrArg (fun returning : Word common first middle => route.reverse.append (returning.append rest))
    (Word.reverse_reverse route)
  (of_eq returned.symm).trans (cancel_between (.nil middle) route.reverse rest)

/-- Two based original route words join by cancelling their exact shared entering-and-returning route. -/
@[expose] def join_routes {first middle last left right next : Fin faceCount}
    (enter : Word common first left) (shared : Word common middle right) (leave : Word common last next)
    (before : Word common left right) (after : Word common right next) :
    Homotopy
      ((enter.append (before.append shared.reverse)).append (shared.append (after.append leave.reverse)))
      (enter.append ((before.append after).append leave.reverse)) := by
  let rest := after.append leave.reverse
  let initial := enter.append before
  have regrouped :
      (enter.append (before.append shared.reverse)).append (shared.append rest) =
        initial.append (shared.reverse.append (shared.append rest)) :=
    (congrArg (fun initial => initial.append (shared.append rest))
      (Word.append_assoc enter before shared.reverse).symm).trans
      (Word.append_assoc initial shared.reverse (shared.append rest))
  have cancelled := (cancel_between initial shared.reverse rest)
  have returned := congrArg (fun returning => initial.append (shared.reverse.append (returning.append rest)))
    (Word.reverse_reverse shared)
  exact (of_eq regrouped).trans ((of_eq returned.symm).trans (cancelled.trans
    (of_eq ((Word.append_assoc enter before rest).trans
      (congrArg (Word.append enter) (Word.append_assoc before after leave.reverse).symm)))))

/-- Attaching a reversed route-pair boundary replaces its old segment by its actual same-endpoint new segment. -/
@[expose] def exchange {base first last : Fin faceCount} (enter : Word common base first)
    (old new : Word common first last) (leave : Word common last base) :
    Homotopy
      ((enter.append ((old.append new.reverse).reverse.append enter.reverse)).append
        (enter.append (old.append leave)))
      (enter.append (new.append leave)) := by
  let cell := (old.append new.reverse).reverse
  let rest := old.append leave
  let initial := enter.append cell
  have regrouped : (enter.append (cell.append enter.reverse)).append (enter.append rest) =
      initial.append (enter.reverse.append (enter.append rest)) :=
    (congrArg (fun beginning => beginning.append (enter.append rest))
      (Word.append_assoc enter cell enter.reverse).symm).trans
        (Word.append_assoc initial enter.reverse (enter.append rest))
  have cell_eq : cell = new.append old.reverse :=
    (Word.reverse_append old new.reverse).trans
      (congrArg (fun returning => returning.append old.reverse) (Word.reverse_reverse new))
  have second : initial.append rest = (enter.append new).append (old.reverse.append (old.append leave)) :=
    (congrArg (fun boundary => (enter.append boundary).append rest) cell_eq).trans
      ((congrArg (fun beginning => beginning.append rest) (Word.append_assoc enter new old.reverse).symm).trans
        (Word.append_assoc (enter.append new) old.reverse rest))
  exact (of_eq regrouped).trans
    ((Homotopy.append (.refl initial) (cancel_reverse enter rest)).trans
      ((of_eq second).trans
        ((Homotopy.append (.refl (enter.append new)) (cancel_reverse old leave)).trans
          (of_eq (Word.append_assoc enter new leave)))))

/-- Actual finite retrace homotopies preserve every same original signed cell coefficient. -/
theorem coefficient_eq {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) (index : Fin owner.internalEdges.length) :
    left.coefficient index = right.coefficient index :=
  (Word.coefficient_toFaceWord index left).symm.trans
    ((original.shared.coefficient_eq index).trans (Word.coefficient_toFaceWord index right))

/-- Actual finite retrace homotopies preserve the product read from the same retained original seam bank. -/
theorem matrix_eq {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) (bank : Bank common) : left.matrix bank = right.matrix bank := by
  refine Homotopy.induction (P := fun {_ _} a b => a.matrix bank = b.matrix bank)
    ?_ ?_ ?_ ?_ ?_ ?_ original
  · intro _ _ word
    rfl
  · intro _ _ _ _ retained
    exact retained.symm
  · intro _ _ _ _ _ before_eq after_eq
    exact before_eq.trans after_eq
  · intro _ _ _ _ _ _ _ before_eq after_eq
    exact (Word.matrix_append bank _ _).trans
      ((congrArg₂ Matrix2.Invertible.mul after_eq before_eq).trans (Word.matrix_append bank _ _).symm)
  · intro _ _ _ _ retained
    exact (Word.matrix_reverse bank _).trans
      ((congrArg Matrix2.Invertible.inverse retained).trans (Word.matrix_reverse bank _).symm)
  · intro _ _ route
    rewrite [Word.matrix_append, Word.matrix_reverse]
    exact Matrix2.Invertible.inverse_mul (by decide) (route.matrix bank)

/-- The same retained original arc scanners independently derive angular displacement invariance under retraces. -/
theorem displacement_eq {bank : Bank common} {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) (arcs : bank.Arcs) : left.displacement arcs = right.displacement arcs := by
  refine Homotopy.induction (P := fun {_ _} a b => a.displacement arcs = b.displacement arcs)
    ?_ ?_ ?_ ?_ ?_ ?_ original
  · intro _ _ word
    rfl
  · intro _ _ _ _ retained
    exact retained.symm
  · intro _ _ _ _ _ before_eq after_eq
    exact before_eq.trans after_eq
  · intro _ _ _ _ _ _ _ before_eq after_eq
    exact (Word.displacement_append arcs _ _).trans
      ((congrArg₂ Lifted.compose before_eq after_eq).trans (Word.displacement_append arcs _ _).symm)
  · intro _ _ _ _ retained
    exact (Word.displacement_reverse arcs _).trans
      ((congrArg Lifted.inverse retained).trans (Word.displacement_reverse arcs _).symm)
  · intro _ _ route
    rewrite [Word.displacement_append, Word.displacement_reverse]
    exact Lifted.compose_inverse (route.displacement arcs)


/-- Independent original coordinate scanners derive equal displacements for the two actual retrace-related words. -/
theorem coordinates_turn {bank : Bank common} {first last : Fin faceCount}
    {left right : Word common first last} (original : Homotopy left right) (arcs : bank.Arcs)
    (source : Transport bank left) (target : Transport bank right)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (source.coordinates arcs vector nonzero).2.turn = (target.coordinates arcs vector nonzero).2.turn :=
  (source.coordinates_turn arcs vector nonzero).trans
    ((original.displacement_eq arcs).trans (target.coordinates_turn arcs vector nonzero).symm)

/-- The two supplied original transport caches have the same actual endpoint ray under the finite retrace relation. -/
theorem ray_eq {bank : Bank common} {first last : Fin faceCount} {left right : Word common first last}
    (original : Homotopy left right) (source : Transport bank left) (target : Transport bank right)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (referenceCorner (owner := owner) last) (transform source.map.matrix vector)
        (transform_nonzero source.map vector nonzero) =
      common.ray (referenceCorner (owner := owner) last) (transform target.map.matrix vector)
        (transform_nonzero target.map vector nonzero) :=
  common.ray_congr rfl (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector)
    (source.map_eq.trans ((original.matrix_eq bank).trans target.map_eq.symm)))
    (transform_nonzero source.map vector nonzero) (transform_nonzero target.map vector nonzero)

/-- The two original independent coordinate scanners retain the same cut count under an actual retrace homotopy. -/
theorem coordinates_crossings {bank : Bank common} {first last : Fin faceCount}
    {left right : Word common first last} (original : Homotopy left right) (arcs : bank.Arcs)
    (source : Transport bank left) (target : Transport bank right)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (source.coordinates arcs vector nonzero).2.crossings = (target.coordinates arcs vector nonzero).2.crossings := by
  let before := source.coordinates arcs vector nonzero
  let after := target.coordinates arcs vector nonzero
  have endpoints := original.ray_eq source target vector nonzero
  let aligned := after.2.cast rfl endpoints.symm
  have turns : before.2.turn = aligned.turn := (original.coordinates_turn arcs source target vector nonzero).trans
    (CoordinateRealization.Refinement.turn_cast rfl endpoints.symm after.2).symm
  exact (before.2.crossings_eq_of_turn_eq aligned turns).trans
    (CoordinateRealization.Refinement.crossings_cast rfl endpoints.symm after.2)

/-- The actual original raw coordinate scanners agree under the same retained finite route/reverse homotopy. -/
theorem coordinates_raw {bank : Bank common} {first last : Fin faceCount}
    {left right : Word common first last} (original : Homotopy left right) (arcs : bank.Arcs)
    (source : Transport bank left) (target : Transport bank right)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Basic.chainRaw coordinatePolynomial
        (Polygon.Turning.point (common.ray (referenceCorner (owner := owner) first) vector nonzero))
        (source.coordinates arcs vector nonzero).2.points =
      Basic.chainRaw coordinatePolynomial
        (Polygon.Turning.point (common.ray (referenceCorner (owner := owner) first) vector nonzero))
        (target.coordinates arcs vector nonzero).2.points := by
  let before := source.coordinates arcs vector nonzero
  let after := target.coordinates arcs vector nonzero
  let initial := Polygon.Turning.vertexQuarterPhase coordinatePolynomial
    (Polygon.Turning.point (common.ray (referenceCorner (owner := owner) first) vector nonzero))
  have endpoint := congrArg (fun direction =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point direction))
    (original.ray_eq source target vector nonzero)
  have counts := original.coordinates_crossings arcs source target vector nonzero
  exact before.2.raw_eq.trans
    ((congrArg₂ (fun phase count : Int => phase - initial + 4 * count) endpoint counts).trans after.2.raw_eq.symm)

end Homotopy

end Word

namespace Transport

/-- Adopt the same original transport caches on a boundary changed by an actual finite retrace homotopy. -/
@[expose] def along {bank : Bank common} {first last : Fin faceCount} {left right : Word common first last}
    (original : Word.Homotopy left right) (retained : Transport bank left) : Transport bank right :=
  { map := retained.map
    map_eq := retained.map_eq.trans (original.matrix_eq bank)
    isometry := retained.isometry
    parameterMap_eq := retained.parameterMap_eq }

/-- Actual boundary homotopy adoption retains the same supplied original map cache literally. -/
theorem along_map {bank : Bank common} {first last : Fin faceCount} {left right : Word common first last}
    (original : Word.Homotopy left right) (retained : Transport bank left) :
    (along original retained).map = retained.map := rfl

end Transport

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Gram)

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index =>
    Gram.Isometry (inputs index).form (chartInputs index).form (matrices index)}
  {shifts : VectorData (Point Rational) faceCount}

namespace Word.Homotopy

/-- Change only equal displayed boundary indices of the same retained retrace derivation. -/
private def cast {first last : Fin faceCount} {left right otherLeft otherRight : Word common first last}
    (left_eq : left = otherLeft) (right_eq : right = otherRight) (original : Homotopy left right) :
    Homotopy otherLeft otherRight := by
  cases left_eq
  cases right_eq
  exact original

/-- Transport the same actual finite retrace derivation through the retained per-face chart geometry.

Every reflexive, reversed, composed and contextual word remains the same
ordered original cell word in the target chart bank. Retrace cancellation
uses its exact original route and reversed route; no turn or matrix
agreement is supplied as a relation constructor.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last : Fin faceCount} {left right : Word common first last} (original : Homotopy left right) :
    Homotopy (left.rechart comparison) (right.rechart comparison) := by
  refine Homotopy.induction (P := fun {_ _} a b => Homotopy (a.rechart comparison) (b.rechart comparison))
    ?_ ?_ ?_ ?_ ?_ ?_ original
  · intro _ _ word
    exact .refl (word.rechart comparison)
  · intro _ _ _ _ retained
    exact .symm retained
  · intro _ _ _ _ _ beforeRetained afterRetained
    exact .trans beforeRetained afterRetained
  · intro _ _ _ _ _ _ _ beforeRetained afterRetained
    exact cast (Word.rechart_append comparison _ _).symm (Word.rechart_append comparison _ _).symm
      (Homotopy.append beforeRetained afterRetained)
  · intro _ _ _ _ retained
    exact cast (Word.rechart_reverse comparison _).symm (Word.rechart_reverse comparison _).symm
      (Homotopy.reverse retained)
  · intro _ _ route
    exact cast ((Word.rechart_append comparison route route.reverse).trans
      (congrArg (Word.append (route.rechart comparison)) (Word.rechart_reverse comparison route))).symm
        (Word.rechart_nil comparison _).symm (Homotopy.cancel (route.rechart comparison))

end Word.Homotopy

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
