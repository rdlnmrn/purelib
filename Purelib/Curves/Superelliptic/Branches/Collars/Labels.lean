module

public import Purelib.Curves.Superelliptic.Branches.Collars
public import Purelib.Data.Fin.Family.Prefix
public import Purelib.Data.Vector.Basic
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-!
# Retained labels for all saved branch collars

Original local label vectors retain their own dimensions and parents.
One scalar count table and total assign each original inner vertex to
its own family block after the same actual finer ordinary vertex bank.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}

/-- Read the original stored inner-vertex count of one actual saved collar row. -/
@[expose] public def innerCount (saved : realized.Collars start requested squareAt)
    (hole : Fin prepared.faces.holes.length) : Nat :=
  (saved.2.2.get hole).geometry.collar.count

set_option genInjectivity false in
/-- The original hole count, actual local-count table, retained size lookup and one family total.

The lookup is retained as a value together with its scalar table readback.
Its total is computed before any label callback. Every table entry keeps
its original saved collar count and bounded hole identity.
-/
public structure InnerCounts (saved : realized.Collars start requested squareAt) : Type where
  /-- The retained hole count with its equality to the original hole list length. -/
  countData : {value : Nat // value = prepared.faces.holes.length}
  /-- The retained structural table of local inner-vertex counts. -/
  valuesData : {table : Data.Vector Nat countData.val //
    ∀ hole : Fin countData.val, table hole = innerCount saved (Fin.cast countData.property hole)}
  /-- The retained natural-indexed size lookup reading the table. -/
  sizesData : {reading : Nat → Nat // ∀ hole : Fin countData.val, reading hole.val = valuesData.val hole}
  /-- The retained one-time sum of the original family block sizes. -/
  totalData : {value : Nat // value = Fin.Family.total countData.val sizesData.val}

namespace InnerCounts

variable {saved : realized.Collars start requested squareAt}

/-- Read the same retained original hole count. -/
@[expose] public def count (retained : InnerCounts saved) : Nat := retained.countData.val

/-- The retained hole count is the exact dimension of the original saved hole family. -/
public theorem count_eq (retained : InnerCounts saved) :
    retained.count = prepared.faces.holes.length := retained.countData.property

/-- Read the same structural table of original local inner counts. -/
@[expose] public def values (retained : InnerCounts saved) : Data.Vector Nat retained.count := retained.valuesData.val

/-- Read the same saved natural-indexed size lookup. -/
@[expose] public def sizes (retained : InnerCounts saved) : Nat → Nat := retained.sizesData.val

/-- Read the same one-time total of the original family blocks. -/
@[expose] public def total (retained : InnerCounts saved) : Nat := retained.totalData.val

/-- The retained total is the original family sum on that same retained size lookup. -/
public theorem total_eq (retained : InnerCounts saved) :
    retained.total = Fin.Family.total retained.count retained.sizes := retained.totalData.property

/-- A bounded retained size reads the original same saved collar count. -/
public theorem size_eq (retained : InnerCounts saved) (hole : Fin prepared.faces.holes.length) :
    retained.sizes (Fin.cast retained.count_eq.symm hole).val = innerCount saved hole := by
  let family : Fin retained.count := Fin.cast retained.count_eq.symm hole
  have restored : Fin.cast retained.count_eq family = hole := Fin.ext rfl
  exact (retained.sizesData.property family).trans
    ((retained.valuesData.property family).trans (congrArg (innerCount saved) restored))

end InnerCounts

/-- Materialize the saved collar counts and compute their original family total once.

The supplied actual preparation gives the original hole count before the
vector callback. Each callback reads only the same already saved row.
The resulting scalar lookup captures that actual count and table, and
one original family fold completes before any global label preparation.
-/
public def prepareInnerCounts
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) : InnerCounts saved :=
  let count := prepared.faces.holes.length
  let read := fun hole : Fin count => innerCount saved hole
  let values := Data.Vector.Basic.vectorOfFn read
  let sizes := fun index : Nat => if below : index < count then values ⟨index, below⟩ else 0
  have valuesRead : ∀ hole : Fin count, values hole = innerCount saved hole :=
    fun hole => Data.Vector.Basic.vectorOfFn_apply read hole
  have sizesRead : ∀ hole : Fin count, sizes hole.val = values hole := by
    intro hole
    change (if below : hole.val < count then values ⟨hole.val, below⟩ else 0) = values hole
    rewrite [dite_eq_left hole.isLt]
    rfl
  let total := Fin.Family.total count sizes
  ⟨⟨count, rfl⟩, ⟨values, valuesRead⟩, ⟨sizes, sizesRead⟩, ⟨total, rfl⟩⟩

/-- One original local vector lifted through its exact original family block.

The retained function has a pointwise scalar identity to the original
family lift. The new vector is the structural map of that SAME supplied
local vector; neither input vector nor label producer is reconstructed.
-/
@[expose] public def LabelRow (shared count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (family : Fin count) (localCount : Nat) (local_eq : localCount = sizes family.val)
    (length : Nat) (localLabels : Data.Vector (Fin (shared + localCount)) length) : Type :=
  (lift : {operation : Fin (shared + localCount) → Fin (shared + total) //
    ∀ vertex, operation vertex =
      Fin.cast (congrArg (Nat.add shared) total_eq.symm)
        (Fin.Family.lift shared count sizes family
          (Fin.cast (congrArg (Nat.add shared) local_eq) vertex))}) ×
    {labels : Data.Vector (Fin (shared + total)) length // labels = Data.Vector.map lift.val localLabels}

/-- Construct one exact family lift and its structural map of the supplied actual vector. -/
public def prepareRow (shared count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (family : Fin count) (localCount : Nat) (local_eq : localCount = sizes family.val)
    (length : Nat) (localLabels : Data.Vector (Fin (shared + localCount)) length) :
    LabelRow shared count sizes total total_eq family localCount local_eq length localLabels :=
  let lift := fun vertex : Fin (shared + localCount) =>
    Fin.cast (congrArg (Nat.add shared) total_eq.symm)
      (Fin.Family.lift shared count sizes family
        (Fin.cast (congrArg (Nat.add shared) local_eq) vertex))
  let labels := Data.Vector.map lift localLabels
  ⟨⟨lift, fun _ => rfl⟩, ⟨labels, rfl⟩⟩

namespace LabelRow

/-- Read one saved final label through its actual structural map and original family lift. -/
public theorem apply_eq (shared count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (family : Fin count) (localCount : Nat) (local_eq : localCount = sizes family.val)
    (length : Nat) (localLabels : Data.Vector (Fin (shared + localCount)) length)
    (row : LabelRow shared count sizes total total_eq family localCount local_eq length localLabels)
    (vertex : Fin length) :
    row.2.val vertex =
      Fin.cast (congrArg (Nat.add shared) total_eq.symm)
        (Fin.Family.lift shared count sizes family
          (Fin.cast (congrArg (Nat.add shared) local_eq) (localLabels vertex))) :=
  ((congrArg (fun values => values vertex) row.2.property).trans
    (Data.Vector.Basic.map_apply row.1.val localLabels vertex)).trans (row.1.property (localLabels vertex))

/-- A retained cap label lift sends each shared vertex to its original prefix index.

Both family casts preserve the same bounded value. The stored lift
supplies its original pointwise law.
-/
public theorem lift_shared {shared count : Nat} {sizes : Nat → Nat}
    {total : Nat} {total_eq : total = Fin.Family.total count sizes}
    {family : Fin count} {localCount : Nat} {local_eq : localCount = sizes family.val}
    {length : Nat} {localLabels : Data.Vector (Fin (shared + localCount)) length}
    (row : LabelRow shared count sizes total total_eq family localCount local_eq length localLabels)
    (index : Fin shared) :
    row.1.val (Fin.castAdd localCount index) = Fin.castAdd total index := by
  have input : Fin.cast (congrArg (Nat.add shared) local_eq) (Fin.castAdd localCount index) =
      Fin.castAdd (sizes family.val) index := Fin.ext rfl
  have lifted := (congrArg (Fin.Family.lift shared count sizes family) input).trans
    (Fin.Family.lift_shared shared count sizes family index)
  exact (row.1.property _).trans
    ((congrArg (Fin.cast (congrArg (Nat.add shared) total_eq.symm)) lifted).trans (Fin.ext rfl))

end LabelRow

end LiftedMeshes.VertexPreparation.Collars

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
