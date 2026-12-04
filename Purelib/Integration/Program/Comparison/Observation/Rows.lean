module

public import Purelib.Integration.Program.Comparison
public import Purelib.Data.List.DependentProduct

/-!
# Ordered programme observations

Original finite programme observations are retained as complete pairs in an
ordered product; no programme or observation producer is run by flattening.
-/

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Observation.Rows

open Purelib.Data.List

/-- An original programme together with its complete retained observation. -/
public abbrev Entry := (program : RefinementProgram) × program.Observation

variable {α : Type} (first second third : List α)
  (programs0 : Fin first.length → RefinementProgram)
  (programs1 : Fin second.length → RefinementProgram)
  (programs2 : Fin third.length → RefinementProgram)
  (observations0 : ∀ index, (programs0 index).Observation)
  (observations1 : ∀ index, (programs1 index).Observation)
  (observations2 : ∀ index, (programs2 index).Observation)

include observations0 observations1 observations2 in
/-- Retain three supplied programme-observation rows in their original order.

Each entry is the supplied programme and its complete supplied observation;
the product materializes no programme, observation or whole-fold producer.
-/
public def bank : DependentProduct ((first ++ second) ++ third) (fun _ => Entry) := by
  let values0 : Fin first.length → Unit := fun _ => ()
  let values1 : Fin second.length → Unit := fun _ => ()
  let values2 : Fin third.length → Unit := fun _ => ()
  let row0 : Fin first.length → Entry := fun index => ⟨programs0 index, observations0 index⟩
  let row1 : Fin second.length → Entry := fun index => ⟨programs1 index, observations1 index⟩
  let row2 : Fin third.length → Entry := fun index => ⟨programs2 index, observations2 index⟩
  let firstBank := DependentProduct.ofFn first row0
  let secondBank := DependentProduct.ofFn second row1
  let thirdBank := DependentProduct.ofFn third row2
  let before := DependentProduct.append (fun _ : Unit => Entry) first second values0 values1 firstBank secondBank
  exact DependentProduct.append (fun _ : Unit => Entry) (first ++ second) third
    (DependentProduct.appendFn first second values0 values1) values2 before thirdBank

include observations0 observations1 observations2 in
/-- The first appended row reads back its exact programme and complete observation. -/
public theorem bank_first (index : Fin first.length) :
    DependentProduct.get ((first ++ second) ++ third)
      (bank first second third programs0 programs1 programs2 observations0 observations1 observations2)
      (DependentProduct.leftIndex (first ++ second) third (DependentProduct.leftIndex first second index)) =
      ⟨programs0 index, observations0 index⟩ := by
  let values0 : Fin first.length → Unit := fun _ => ()
  let values1 : Fin second.length → Unit := fun _ => ()
  let values2 : Fin third.length → Unit := fun _ => ()
  let row0 : Fin first.length → Entry := fun i => ⟨programs0 i, observations0 i⟩
  let row1 : Fin second.length → Entry := fun i => ⟨programs1 i, observations1 i⟩
  let row2 : Fin third.length → Entry := fun i => ⟨programs2 i, observations2 i⟩
  let firstBank := DependentProduct.ofFn first row0
  let secondBank := DependentProduct.ofFn second row1
  let thirdBank := DependentProduct.ofFn third row2
  let before := DependentProduct.append (fun _ : Unit => Entry) first second values0 values1 firstBank secondBank
  exact eq_of_heq ((DependentProduct.get_append_left (fun _ : Unit => Entry) (first ++ second) third
    (DependentProduct.appendFn first second values0 values1) values2 before thirdBank
    (DependentProduct.leftIndex first second index)).trans
    ((DependentProduct.get_append_left (fun _ : Unit => Entry) first second values0 values1
      firstBank secondBank index).trans
      (heq_of_eq (DependentProduct.get_ofFn first row0 index))))

include observations0 observations1 observations2 in
/-- The middle appended row reads back its exact programme and complete observation. -/
public theorem bank_second (index : Fin second.length) :
    DependentProduct.get ((first ++ second) ++ third)
      (bank first second third programs0 programs1 programs2 observations0 observations1 observations2)
      (DependentProduct.leftIndex (first ++ second) third (DependentProduct.rightIndex first second index)) =
      ⟨programs1 index, observations1 index⟩ := by
  let values0 : Fin first.length → Unit := fun _ => ()
  let values1 : Fin second.length → Unit := fun _ => ()
  let values2 : Fin third.length → Unit := fun _ => ()
  let row0 : Fin first.length → Entry := fun i => ⟨programs0 i, observations0 i⟩
  let row1 : Fin second.length → Entry := fun i => ⟨programs1 i, observations1 i⟩
  let row2 : Fin third.length → Entry := fun i => ⟨programs2 i, observations2 i⟩
  let firstBank := DependentProduct.ofFn first row0
  let secondBank := DependentProduct.ofFn second row1
  let thirdBank := DependentProduct.ofFn third row2
  let before := DependentProduct.append (fun _ : Unit => Entry) first second values0 values1 firstBank secondBank
  exact eq_of_heq ((DependentProduct.get_append_left (fun _ : Unit => Entry) (first ++ second) third
    (DependentProduct.appendFn first second values0 values1) values2 before thirdBank
    (DependentProduct.rightIndex first second index)).trans
    ((DependentProduct.get_append_right (fun _ : Unit => Entry) first second values0 values1
      firstBank secondBank index).trans
      (heq_of_eq (DependentProduct.get_ofFn second row1 index))))

include observations0 observations1 observations2 in
/-- The last appended row reads back its exact programme and complete observation. -/
public theorem bank_third (index : Fin third.length) :
    DependentProduct.get ((first ++ second) ++ third)
      (bank first second third programs0 programs1 programs2 observations0 observations1 observations2)
      (DependentProduct.rightIndex (first ++ second) third index) = ⟨programs2 index, observations2 index⟩ := by
  let values0 : Fin first.length → Unit := fun _ => ()
  let values1 : Fin second.length → Unit := fun _ => ()
  let values2 : Fin third.length → Unit := fun _ => ()
  let row0 : Fin first.length → Entry := fun i => ⟨programs0 i, observations0 i⟩
  let row1 : Fin second.length → Entry := fun i => ⟨programs1 i, observations1 i⟩
  let row2 : Fin third.length → Entry := fun i => ⟨programs2 i, observations2 i⟩
  let firstBank := DependentProduct.ofFn first row0
  let secondBank := DependentProduct.ofFn second row1
  let thirdBank := DependentProduct.ofFn third row2
  let before := DependentProduct.append (fun _ : Unit => Entry) first second values0 values1 firstBank secondBank
  exact eq_of_heq ((DependentProduct.get_append_right (fun _ : Unit => Entry) (first ++ second) third
    (DependentProduct.appendFn first second values0 values1) values2 before thirdBank index).trans
      (heq_of_eq (DependentProduct.get_ofFn third row2 index)))

/-- Equal retained programme-observation pairs contain the same complete observation. -/
public theorem observation_original (left right : Entry) (same : left = right) : HEq left.2 right.2 := by
  cases same
  exact HEq.rfl

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Observation.Rows
