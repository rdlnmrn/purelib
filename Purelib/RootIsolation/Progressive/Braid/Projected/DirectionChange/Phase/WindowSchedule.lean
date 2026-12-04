module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Seam
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Split.Window
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Product.Code

/-! # A checked cut attempt for each gap of the original phase bank -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)

universe u

namespace WindowSchedule

/-- Read the left class index of an original adjacent gap. -/
public abbrev left {size : Nat} (gap : Fin (size - 1)) : Fin size :=
  ⟨gap.val, Nat.lt_trans (Nat.lt_succ_self _) (Nat.add_lt_of_lt_sub gap.isLt)⟩

/-- Read the right class index of an original adjacent gap. -/
public abbrev right {size : Nat} (gap : Fin (size - 1)) : Fin size :=
  ⟨gap.val + 1, Nat.add_lt_of_lt_sub gap.isLt⟩

/-- Consecutive cut entries refer to the same literal middle class index. -/
public theorem shared {size : Nat} {first last : Fin (size - 1)} (consecutive : last.val = first.val + 1) :
    right first = left last :=
  Fin.eq_of_val_eq consecutive.symm

end WindowSchedule

variable {Item : Type u} {source : Item → GeometricApproximation} {input : List Item}
  {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  (block : Block events)
  (pair : Item → Fin (count * count))
  (crossing : (item : Item) → Crossing first last (boxes (Code.left (pair item))) (boxes (Code.right (pair item))))

set_option genInjectivity false in
/-- An original adjacent gap retains its paid named bounds and the exact event-table attempt. -/
public structure WindowGap (left right : Group source) where
  /-- Bounds paid from the two original simultaneous phase classes. -/
  named : Seam left right
  /-- The corresponding checked window split or the original unsuccessful attempt. -/
  result : block.WindowSplit (pair left.representative) (pair right.representative)
    named.leftUpper named.rightLower (crossing left.representative).window.upper
    (crossing right.representative).window.lower

/-- Read the actual split and representative memberships from a paid gap.

The original entry still retains the rational request and its checked result.
For an unresolved entry that same result supplies its diagnostic. -/
public def WindowGap.paid? {left right : Group source} (entry : WindowGap block pair crossing left right) :
    Option {split : block.Split //
      pair left.representative ∈ split.left.indices ∧ pair right.representative ∈ split.right.indices} :=
  match entry.result with
  | .paid _ split _ _ past future => some ⟨split, past, future⟩
  | .blocked _ _ _ => none
  | .empty _ => none

/-- The stored attempt at every original adjacent pair of class indices, in their sorted order. -/
public abbrev WindowSchedule (classes : Sorted source input) :=
  DependentVector (fun gap : Fin (classes.groups.length - 1) =>
    WindowGap block pair crossing (classes.groups.get (WindowSchedule.left gap))
      (classes.groups.get (WindowSchedule.right gap)))

/-- Pay a named gap once and check its exact original event-table proposal. -/
public def WindowGap.prepare (left right : Group source)
    (order : Earlier (source left.representative) (source right.representative))
    (found : ∀ item, events.get (pair item) = .crossing (crossing item))
    (inside : ∀ item, pair item ∈ block.indices) : WindowGap block pair crossing left right :=
  let named := Seam.prepare left right order
  ⟨named, block.splitNamedGap named.leftUpper named.rightLower (found left.representative)
    (found right.representative) (inside left.representative) (inside right.representative)⟩

/-- Materialize one checked attempt for every original adjacent gap.

The bank retains the exact sorter positions and every original diagnostic.
Each entry uses the paid gap of the same sort and the two literal event
rows associated with its class representatives. -/
public def WindowSchedule.prepare (classes : Sorted source input)
    (found : ∀ item, events.get (pair item) = .crossing (crossing item))
    (inside : ∀ item, pair item ∈ block.indices) : WindowSchedule block pair crossing classes :=
  DependentVector.ofFn fun gap =>
    let left := WindowSchedule.left gap
    let right := WindowSchedule.right gap
    let paid := classes.separation.between left right (Nat.lt_succ_self gap.val)
    WindowGap.prepare block pair crossing (classes.groups.get left) (classes.groups.get right) paid found inside

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder
