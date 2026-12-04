module

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.List.DependentProduct
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Append

/-!
# Ordered rows of original curve and winding comparisons

Ordered append retains every original prepared curve and full winding comparison.
The row embeddings preserve their actual finite indices and scan records.
-/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison.Rows

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

set_option genInjectivity false in
/-- The actual original curve, interval and complete preparation are kept together. -/
public structure Root where
  /-- The original rational curve. -/
  curve : RationalCurve
  /-- The starting parameter value of the curve interval. -/
  start : Rational
  /-- The stopping parameter value of the curve interval. -/
  stop : Rational
  /-- The complete turning preparation of the curve on its interval. -/
  prepared : Prepared curve start stop

namespace Root

/-- Read the edge owned by the supplied original preparation. -/
@[expose] public def edge (value : Root) := value.prepared.edge

end Root

section Rows

variable {α : Type} {parameter : Rational} (first second third : List α)
  (roots0 : Fin first.length → Root) (roots1 : Fin second.length → Root)
  (roots2 : Fin third.length → Root)
  (scans0 : ∀ leaf, Comparison (roots0 leaf).edge parameter)
  (scans1 : ∀ leaf, Comparison (roots1 leaf).edge parameter)
  (scans2 : ∀ leaf, Comparison (roots2 leaf).edge parameter)

/-- Retain the actual ordered two-row root lookup. -/
public def roots01 : Fin (first ++ second).length → Root :=
  DependentProduct.appendFn first second roots0 roots1

/-- Retain the actual ordered three-row root lookup. -/
public def roots : Fin ((first ++ second) ++ third).length → Root :=
  DependentProduct.appendFn (first ++ second) third (roots01 first second roots0 roots1) roots2

/-- Materialize the first two original scan rows without invoking a scanner. -/
public def scans01 : DependentProduct (first ++ second)
    (fun leaf => Comparison ((roots01 first second roots0 roots1) leaf).edge parameter) :=
  DependentProduct.append (fun root : Root => Comparison root.edge parameter) first second roots0 roots1
    (DependentProduct.ofFn first scans0) (DependentProduct.ofFn second scans1)

/-- Materialize the three original scan rows in their retained chronological order. -/
public def scans : DependentProduct ((first ++ second) ++ third)
    (fun leaf => Comparison ((roots first second third roots0 roots1 roots2) leaf).edge parameter) :=
  DependentProduct.append (fun root : Root => Comparison root.edge parameter) (first ++ second) third
    (roots01 first second roots0 roots1) roots2 (scans01 first second roots0 roots1 scans0 scans1)
    (DependentProduct.ofFn third scans2)

/-- Each original row's first coordinate embeds into the complete ordered word. -/
public def index0 (leaf : Fin first.length) : Fin ((first ++ second) ++ third).length :=
  DependentProduct.leftIndex (first ++ second) third (DependentProduct.leftIndex first second leaf)

/-- Each original row's middle coordinate embeds after the first row. -/
public def index1 (leaf : Fin second.length) : Fin ((first ++ second) ++ third).length :=
  DependentProduct.leftIndex (first ++ second) third (DependentProduct.rightIndex first second leaf)

/-- Each original row's last coordinate embeds after both preceding rows. -/
public def index2 (leaf : Fin third.length) : Fin ((first ++ second) ++ third).length :=
  DependentProduct.rightIndex (first ++ second) third leaf

/-- The first row embedding is the original nested left occurrence. -/
public theorem index0_original (leaf : Fin first.length) : index0 first second third leaf =
    DependentProduct.leftIndex (first ++ second) third (DependentProduct.leftIndex first second leaf) := by rfl

/-- The middle row embedding is the original left-then-right occurrence. -/
public theorem index1_original (leaf : Fin second.length) : index1 first second third leaf =
    DependentProduct.leftIndex (first ++ second) third (DependentProduct.rightIndex first second leaf) := by rfl

/-- The last row embedding is the original right occurrence. -/
public theorem index2_original (leaf : Fin third.length) : index2 first second third leaf =
    DependentProduct.rightIndex (first ++ second) third leaf := by rfl

/-- The first flattened root is the exact original root at that row index. -/
public theorem roots_index0 (leaf : Fin first.length) :
    roots first second third roots0 roots1 roots2 (index0 first second third leaf) = roots0 leaf := by
  unfold roots index0 roots01
  rewrite [DependentProduct.appendFn_left, DependentProduct.appendFn_left]
  rfl

/-- The second flattened root is the exact original root at that row index. -/
public theorem roots_index1 (leaf : Fin second.length) :
    roots first second third roots0 roots1 roots2 (index1 first second third leaf) = roots1 leaf := by
  unfold roots index1 roots01
  rewrite [DependentProduct.appendFn_left, DependentProduct.appendFn_right]
  rfl

/-- The third flattened root is the exact original root at that row index. -/
public theorem roots_index2 (leaf : Fin third.length) :
    roots first second third roots0 roots1 roots2 (index2 first second third leaf) = roots2 leaf := by
  unfold roots index2
  exact DependentProduct.appendFn_right _ _ _ _ _

/-- Flattened first-row scan lookup retains the complete supplied comparison. -/
public theorem scans_index0 (leaf : Fin first.length) :
    HEq (DependentProduct.get ((first ++ second) ++ third)
      (scans first second third roots0 roots1 roots2 scans0 scans1 scans2) (index0 first second third leaf))
      (scans0 leaf) := by
  unfold scans scans01 index0
  exact (DependentProduct.get_append_left _ _ _ _ _ _ _ _).trans
    ((DependentProduct.get_append_left _ _ _ _ _ _ _ _).trans
      (heq_of_eq (DependentProduct.get_ofFn first scans0 leaf)))

/-- Flattened second-row scan lookup retains the complete supplied comparison. -/
public theorem scans_index1 (leaf : Fin second.length) :
    HEq (DependentProduct.get ((first ++ second) ++ third)
      (scans first second third roots0 roots1 roots2 scans0 scans1 scans2) (index1 first second third leaf))
      (scans1 leaf) := by
  unfold scans scans01 index1
  exact (DependentProduct.get_append_left _ _ _ _ _ _ _ _).trans
    ((DependentProduct.get_append_right _ _ _ _ _ _ _ _).trans
      (heq_of_eq (DependentProduct.get_ofFn second scans1 leaf)))

/-- Flattened third-row scan lookup retains the complete supplied comparison. -/
public theorem scans_index2 (leaf : Fin third.length) :
    HEq (DependentProduct.get ((first ++ second) ++ third)
      (scans first second third roots0 roots1 roots2 scans0 scans1 scans2) (index2 first second third leaf))
      (scans2 leaf) := by
  unfold scans index2
  exact (DependentProduct.get_append_right _ _ _ _ _ _ _ _).trans
    (heq_of_eq (DependentProduct.get_ofFn third scans2 leaf))

end Rows

/-- The two original index tables enumerate the appended word in its exact order.

The left and right bounded embeddings use the same actual original list lengths;
no permutation or occurrence is discarded.
-/
private theorem append_indices {α : Type} (first second : List α) :
    List.ofFn (DependentProduct.leftIndex first second) ++
      List.ofFn (DependentProduct.rightIndex first second) =
        List.ofFn (fun index : Fin (first ++ second).length => index) := by
  let size : (first ++ second).length = first.length + second.length := Append.length_append first second
  let value : Fin (first.length + second.length) → Fin (first ++ second).length := Fin.cast size.symm
  have whole : List.ofFn value = List.ofFn (fun index : Fin (first ++ second).length => index) := by
    apply OfFn.Basic.ofFn_congr_size size.symm
    intro left right same
    apply Fin.ext
    exact same
  have before : List.ofFn (fun index : Fin first.length =>
      value (index.castLE (Nat.le_add_right first.length second.length))) =
      List.ofFn (DependentProduct.leftIndex first second) := by
    apply OfFn.Basic.ofFn_congr
    intro index
    apply Fin.ext
    exact (DependentProduct.leftIndex_val first second index).symm
  have after : List.ofFn (fun index : Fin second.length => value (index.natAdd first.length)) =
      List.ofFn (DependentProduct.rightIndex first second) := by
    apply OfFn.Basic.ofFn_congr
    intro index
    apply Fin.ext
    exact (DependentProduct.rightIndex_val first second index).symm
  exact ((congrArg₂ List.append before after).symm.trans (OfFn.Basic.ofFn_add (function := value)).symm).trans whole

/-- The three actual row-index tables enumerate every appended position in chronological order. -/
public theorem three_indices {α : Type} (first second third : List α) :
    (List.ofFn (index0 first second third) ++ List.ofFn (index1 first second third)) ++
      List.ofFn (index2 first second third) =
        List.ofFn (fun index : Fin ((first ++ second) ++ third).length => index) := by
  have nested := congrArg (fun entries => entries.map (DependentProduct.leftIndex (first ++ second) third))
    (append_indices first second)
  rewrite [Map.map_append, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at nested
  change List.ofFn (index0 first second third) ++ List.ofFn (index1 first second third) =
    List.ofFn (DependentProduct.leftIndex (first ++ second) third) at nested
  exact (congrArg (fun before => before ++ List.ofFn (index2 first second third)) nested).trans
    (append_indices (first ++ second) third)

/-- Row lengths are read from the three supplied original occurrence lists. -/
@[expose] public def counts {α : Type} (first second third : List α) (position : Fin 3) : Nat :=
  Fin.cases first.length (fun tail => Fin.cases second.length (fun _ => third.length) tail) position

/-- Each actual row index embeds into the flattened three-row occurrence word. -/
@[expose] public def indices {α : Type} (first second third : List α) :
    (position : Fin 3) → Fin (counts first second third position) → Fin ((first ++ second) ++ third).length :=
  Fin.cases (index0 first second third)
    (fun tail => Fin.cases (index1 first second third) (fun _ => index2 first second third) tail)

section RowSelection

variable {α : Type} {parameter : Rational} (first second third : List α)
  (roots0 : Fin first.length → Root) (roots1 : Fin second.length → Root)
  (roots2 : Fin third.length → Root)
  (scans0 : ∀ leaf, Comparison (roots0 leaf).edge parameter)
  (scans1 : ∀ leaf, Comparison (roots1 leaf).edge parameter)
  (scans2 : ∀ leaf, Comparison (roots2 leaf).edge parameter)

/-- Select the same original root at its original row and local index. -/
public def rowRoots : (position : Fin 3) → Fin (counts first second third position) → Root :=
  Fin.cases roots0 (fun tail => Fin.cases roots1 (fun _ => roots2) tail)

/-- Select the same original scan at its original row and local index. -/
public def rowScans : ∀ position leaf,
    Comparison ((rowRoots first second third roots0 roots1 roots2 position leaf).edge) parameter :=
  Fin.cases scans0 (fun tail => Fin.cases scans1 (fun _ => scans2) tail)

/-- Each flattened selected edge is the original row edge. -/
public theorem edge_original (position : Fin 3) (leaf : Fin (counts first second third position)) :
    (roots first second third roots0 roots1 roots2 (indices first second third position leaf)).edge =
      (rowRoots first second third roots0 roots1 roots2 position leaf).edge := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) position with rfl | rfl | rfl
  · exact congrArg Root.edge (roots_index0 first second third roots0 roots1 roots2 leaf)
  · exact congrArg Root.edge (roots_index1 first second third roots0 roots1 roots2 leaf)
  · exact congrArg Root.edge (roots_index2 first second third roots0 roots1 roots2 leaf)

/-- Each flattened scan is the exact complete original row comparison. -/
public theorem scan_original (position : Fin 3) (leaf : Fin (counts first second third position)) :
    HEq (DependentProduct.get ((first ++ second) ++ third)
      (scans first second third roots0 roots1 roots2 scans0 scans1 scans2)
      (indices first second third position leaf))
      (rowScans first second third roots0 roots1 roots2 scans0 scans1 scans2 position leaf) := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) position with rfl | rfl | rfl
  · exact scans_index0 first second third roots0 roots1 roots2 scans0 scans1 scans2 leaf
  · exact scans_index1 first second third roots0 roots1 roots2 scans0 scans1 scans2 leaf
  · exact scans_index2 first second third roots0 roots1 roots2 scans0 scans1 scans2 leaf

end RowSelection

section IndexedRows

variable {parameter : Rational} (counts : Fin 3 → Nat)
  (curves : (position : Fin 3) → Fin (counts position) → RationalCurve)
  (starts stops : (position : Fin 3) → Fin (counts position) → Rational)
  (roots : ∀ position leaf, Prepared (curves position leaf) (starts position leaf) (stops position leaf))
  (scans : ∀ position leaf, Comparison (roots position leaf).edge parameter)

/-- Materialize the original bounded positions of one retained row. -/
public abbrev indexWord (count : Nat) : List Nat := List.ofFn (fun leaf : Fin count => leaf.val)

/-- The exact three original index rows, in order. -/
public abbrev indexWords (counts : Fin 3 → Nat) : List Nat :=
  (indexWord (counts 0) ++ indexWord (counts 1)) ++ indexWord (counts 2)

/-- The three finite row sizes are the original local index sizes. -/
public theorem indexLengths : ∀ position : Fin 3,
    Rows.counts (List.ofFn (fun leaf : Fin (counts 0) => leaf.val))
      (List.ofFn (fun leaf : Fin (counts 1) => leaf.val))
      (List.ofFn (fun leaf : Fin (counts 2) => leaf.val)) position = counts position := by
  intro position
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with rfl | rfl | rfl
  · exact OfFn.Basic.length_ofFn
  · exact OfFn.Basic.length_ofFn
  · exact OfFn.Basic.length_ofFn

include curves starts stops roots scans in
/-- Flatten the supplied original root and scan rows once. -/
@[expose] public def ofIndexed :
  (flatRoot : Fin (indexWords counts).length → Rows.Root) ×
    DependentProduct (indexWords counts) (fun leaf => Comparison (flatRoot leaf).edge parameter) := by
  let first := indexWord (counts 0)
  let second := indexWord (counts 1)
  let third := indexWord (counts 2)
  let length0 : first.length = counts 0 := indexLengths counts 0
  let length1 : second.length = counts 1 := indexLengths counts 1
  let length2 : third.length = counts 2 := indexLengths counts 2
  let roots0 : Fin first.length → Rows.Root := fun leaf =>
    ⟨curves 0 (Fin.cast length0 leaf), starts 0 (Fin.cast length0 leaf),
      stops 0 (Fin.cast length0 leaf), roots 0 (Fin.cast length0 leaf)⟩
  let roots1 : Fin second.length → Rows.Root := fun leaf =>
    ⟨curves 1 (Fin.cast length1 leaf), starts 1 (Fin.cast length1 leaf),
      stops 1 (Fin.cast length1 leaf), roots 1 (Fin.cast length1 leaf)⟩
  let roots2 : Fin third.length → Rows.Root := fun leaf =>
    ⟨curves 2 (Fin.cast length2 leaf), starts 2 (Fin.cast length2 leaf),
      stops 2 (Fin.cast length2 leaf), roots 2 (Fin.cast length2 leaf)⟩
  let scans0 := fun leaf : Fin first.length => scans 0 (Fin.cast length0 leaf)
  let scans1 := fun leaf : Fin second.length => scans 1 (Fin.cast length1 leaf)
  let scans2 := fun leaf : Fin third.length => scans 2 (Fin.cast length2 leaf)
  let flatRoot := Rows.roots first second third roots0 roots1 roots2
  let flatBank := Rows.scans first second third roots0 roots1 roots2 scans0 scans1 scans2
  exact ⟨flatRoot, flatBank⟩

/-- Embed a retained original local coordinate into the exact three-row word. -/
@[expose] public def embed (counts : Fin 3 → Nat) (position : Fin 3) (leaf : Fin (counts position)) :
    Fin (indexWords counts).length :=
  Rows.indices (indexWord (counts 0)) (indexWord (counts 1)) (indexWord (counts 2)) position
    (Fin.cast (indexLengths counts position).symm leaf)

include curves starts stops roots scans in
/-- Flattened entries preserve each original prepared root and complete scan.

The index is the original bounded row index transported into the ordered flat word.
-/
public theorem ofIndexed_original : ∀ position leaf,
    (ofIndexed counts curves starts stops roots scans).1 (embed counts position leaf) =
        ⟨curves position leaf, starts position leaf, stops position leaf, roots position leaf⟩ ∧
      HEq (DependentProduct.get (indexWords counts) (ofIndexed counts curves starts stops roots scans).2
        (embed counts position leaf)) (scans position leaf) := by
  let first : List Nat := List.ofFn (fun leaf : Fin (counts 0) => leaf.val)
  let second : List Nat := List.ofFn (fun leaf : Fin (counts 1) => leaf.val)
  let third : List Nat := List.ofFn (fun leaf : Fin (counts 2) => leaf.val)
  let length0 : first.length = counts 0 := OfFn.Basic.length_ofFn
  let length1 : second.length = counts 1 := OfFn.Basic.length_ofFn
  let length2 : third.length = counts 2 := OfFn.Basic.length_ofFn
  let roots0 : Fin first.length → Rows.Root := fun leaf =>
    ⟨curves 0 (Fin.cast length0 leaf), starts 0 (Fin.cast length0 leaf),
      stops 0 (Fin.cast length0 leaf), roots 0 (Fin.cast length0 leaf)⟩
  let roots1 : Fin second.length → Rows.Root := fun leaf =>
    ⟨curves 1 (Fin.cast length1 leaf), starts 1 (Fin.cast length1 leaf),
      stops 1 (Fin.cast length1 leaf), roots 1 (Fin.cast length1 leaf)⟩
  let roots2 : Fin third.length → Rows.Root := fun leaf =>
    ⟨curves 2 (Fin.cast length2 leaf), starts 2 (Fin.cast length2 leaf),
      stops 2 (Fin.cast length2 leaf), roots 2 (Fin.cast length2 leaf)⟩
  let scans0 := fun leaf : Fin first.length => scans 0 (Fin.cast length0 leaf)
  let scans1 := fun leaf : Fin second.length => scans 1 (Fin.cast length1 leaf)
  let scans2 := fun leaf : Fin third.length => scans 2 (Fin.cast length2 leaf)
  let flatRoot := Rows.roots first second third roots0 roots1 roots2
  let flatBank := Rows.scans first second third roots0 roots1 roots2 scans0 scans1 scans2
  let flatScans := DependentProduct.get ((first ++ second) ++ third) flatBank
  let index := fun position leaf => Rows.indices first second third position
    (Fin.cast (indexLengths counts position).symm leaf)
  change ∀ position leaf, flatRoot (index position leaf) =
    ⟨curves position leaf, starts position leaf, stops position leaf, roots position leaf⟩ ∧
    HEq (flatScans (index position leaf)) (scans position leaf)

  intro position leaf
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with rfl | rfl | rfl
  · have back : Fin.cast length0 (Fin.cast length0.symm leaf) = leaf := by
      apply Fin.ext
      rewrite [Fin.val_cast, Fin.val_cast]
      rfl
    have originalRoot := Rows.roots_index0 first second third roots0 roots1 roots2
      (Fin.cast length0.symm leaf)
    have originalScan := Rows.scans_index0 first second third roots0 roots1 roots2 scans0 scans1 scans2
      (Fin.cast length0.symm leaf)
    change flatRoot (index 0 leaf) = roots0 (Fin.cast length0.symm leaf) at originalRoot
    change HEq (flatScans (index 0 leaf)) (scans 0 (Fin.cast length0 (Fin.cast length0.symm leaf))) at originalScan
    dsimp only [roots0, roots1, roots2] at originalRoot
    rewrite [back] at originalRoot originalScan
    exact ⟨originalRoot, originalScan⟩
  · have back : Fin.cast length1 (Fin.cast length1.symm leaf) = leaf := by
      apply Fin.ext
      rewrite [Fin.val_cast, Fin.val_cast]
      rfl
    have originalRoot := Rows.roots_index1 first second third roots0 roots1 roots2
      (Fin.cast length1.symm leaf)
    have originalScan := Rows.scans_index1 first second third roots0 roots1 roots2 scans0 scans1 scans2
      (Fin.cast length1.symm leaf)
    change flatRoot (index 1 leaf) = roots1 (Fin.cast length1.symm leaf) at originalRoot
    change HEq (flatScans (index 1 leaf)) (scans 1 (Fin.cast length1 (Fin.cast length1.symm leaf))) at originalScan
    dsimp only [roots0, roots1, roots2] at originalRoot
    rewrite [back] at originalRoot originalScan
    exact ⟨originalRoot, originalScan⟩
  · have back : Fin.cast length2 (Fin.cast length2.symm leaf) = leaf := by
      apply Fin.ext
      rewrite [Fin.val_cast, Fin.val_cast]
      rfl
    have originalRoot := Rows.roots_index2 first second third roots0 roots1 roots2
      (Fin.cast length2.symm leaf)
    have originalScan := Rows.scans_index2 first second third roots0 roots1 roots2 scans0 scans1 scans2
      (Fin.cast length2.symm leaf)
    change flatRoot (index 2 leaf) = roots2 (Fin.cast length2.symm leaf) at originalRoot
    change HEq (flatScans (index 2 leaf)) (scans 2 (Fin.cast length2 (Fin.cast length2.symm leaf))) at originalScan
    dsimp only [roots0, roots1, roots2] at originalRoot
    rewrite [back] at originalRoot originalScan
    exact ⟨originalRoot, originalScan⟩

end IndexedRows

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison.Rows
