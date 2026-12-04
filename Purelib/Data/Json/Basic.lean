module

-- The public numeric field retains the original decimal scalar owner.
public import Purelib.Data.Json.Number
-- Exposed diagnostics retain the original native String append record.
public import Purelib.Data.String.Basic
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite JSON values

JSON values retain ordered arrays and finite object entries. Object construction
uses a deterministic bytewise key order and replaces earlier duplicate keys.
-/

namespace Purelib.Data

set_option genInjectivity false in
/-- A finite JSON value containing scalar data, ordered arrays and object fields.

The scalar numeric representation retains Lean's original mantissa and decimal
exponent. Object operations normalize finite field lists without ordered maps. -/
public inductive Json where
  /-- The JSON null value. -/ | null
  /-- A Boolean JSON value. -/ | bool (value : Bool)
  /-- A numeric JSON value with the original decimal scalar representation. -/
  | num (value : Lean.JsonNumber)
  /-- A Unicode string retaining its original UTF-8 bytes. -/ | str (value : String)
  /-- An ordered finite array of JSON values. -/ | arr (values : Array Json)
  /-- A finite list of JSON object fields; object operations canonicalize this list. -/
  | obj (fields : List (String × Json))

constructive_injectivity Json

namespace Json

mutual

/-- The number of JSON constructors on a longest root-to-leaf path.

Array entries and raw object field values contribute their original nesting
depths. Scalar contents and object keys contribute no additional depth. -/
public def depth (value : Json) : Nat :=
  match value with
  | .arr ⟨entries⟩ => Nat.succ (arrayDepth entries 0)
  | .obj fields => Nat.succ (objectDepth fields 0)
  | .null | .bool _ | .num _ | .str _ => 1
termination_by structural value

/-- Accumulate the maximum depth of the original array entries. -/
private def arrayDepth (entries : List Json) (best : Nat) : Nat :=
  match entries with
  | [] => best
  | entry :: rest => arrayDepth rest (Nat.max best entry.depth)
termination_by structural entries

/-- Accumulate the maximum depth of the original object field values. -/
private def objectDepth (entries : List (String × Json)) (best : Nat) : Nat :=
  match entries with
  | [] => best
  | (_, entry) :: rest => objectDepth rest (Nat.max best entry.depth)
termination_by structural entries

end

/-- Every JSON value has a positive depth, including empty containers. -/
public theorem depthPositive (value : Json) : 0 < value.depth := by
  cases value with
  | null => exact Nat.zero_lt_succ _
  | bool _ => exact Nat.zero_lt_succ _
  | num _ => exact Nat.zero_lt_succ _
  | str _ => exact Nat.zero_lt_succ _
  | arr entries =>
      cases entries
      exact Nat.zero_lt_succ _
  | obj _ => exact Nat.zero_lt_succ _

/-- The maximum over original array entries bounds its accumulator and every entry. -/
private theorem arrayDepthBound (entries : List Json) :
    ∀ best, best ≤ arrayDepth entries best ∧
      ∀ entry, entry ∈ entries → entry.depth ≤ arrayDepth entries best := by
  induction entries with
  | nil =>
      intro best
      exact ⟨Nat.le_refl _, fun _ member => nomatch member⟩
  | cons head tail ih =>
      intro best
      have available := ih (Nat.max best head.depth)
      refine ⟨Nat.le_trans (Nat.Order.le_max_left _ _) available.1, ?_⟩
      intro entry member
      cases member with
      | head =>
          change head.depth ≤ arrayDepth tail (Nat.max best head.depth)
          exact Nat.le_trans (Nat.Order.le_max_right _ _) available.1
      | tail _ member =>
          exact available.2 entry member

/-- The maximum over raw object fields bounds its accumulator and every value. -/
private theorem objectDepthBound (entries : List (String × Json)) :
    ∀ best, best ≤ objectDepth entries best ∧
      ∀ field, field ∈ entries → field.2.depth ≤ objectDepth entries best := by
  induction entries with
  | nil =>
      intro best
      exact ⟨Nat.le_refl _, fun _ member => nomatch member⟩
  | cons head tail ih =>
      rcases head with ⟨key, child⟩
      intro best
      have available := ih (Nat.max best child.depth)
      refine ⟨Nat.le_trans (Nat.Order.le_max_left _ _) available.1, ?_⟩
      intro field member
      cases member with
      | head =>
          change child.depth ≤ objectDepth tail (Nat.max best child.depth)
          exact Nat.le_trans (Nat.Order.le_max_right _ _) available.1
      | tail _ member =>
          exact available.2 field member

/-- An original array entry is strictly shallower than its containing JSON value. -/
public theorem depthArray {entry : Json} {entries : Array Json}
    (member : entry ∈ entries.toList) : entry.depth < (.arr entries : Json).depth := by
  cases entries with
  | mk entries =>
    change entry.depth < Nat.succ (arrayDepth entries 0)
    exact Nat.lt_succ_of_le ((arrayDepthBound entries 0).2 entry member)

/-- Insert a field in a sorted finite object, replacing an existing matching key.

The retained fields before and after the selected key keep their original values
and order. Replacement implements the original last-occurrence-wins behavior. -/
@[expose] public def insertField (key : String) (value : Json) :
    List (String × Json) → List (String × Json)
  | [] => [(key, value)]
  | (priorKey, priorValue) :: rest =>
      match Purelib.Data.String.compare key priorKey with
      | .lt => (key, value) :: (priorKey, priorValue) :: rest
      | .eq => (key, value) :: rest
      | .gt => (priorKey, priorValue) :: insertField key value rest

/-- Canonicalize finite object fields in their original insertion order.

Each later field replaces the earlier field at its key. The resulting entries
have increasing key order and retain the last value for every key. -/
@[expose] public def objectFields (fields : List (String × Json)) : List (String × Json) :=
  let rec loop (remaining : List (String × Json)) (retained : List (String × Json)) :=
    match remaining with
    | [] => retained
    | (key, value) :: rest => loop rest (insertField key value retained)
  loop fields []

/-- An inserted object field is either the supplied pair or an original retained pair.

Key ordering decides only which input pairs survive. Insertion preserves their
complete keys and values. -/
private theorem insertFieldMember
    (key : String) (value : Json) (fields : List (String × Json))
    {field : String × Json} (member : field ∈ insertField key value fields) :
    field = (key, value) ∨ field ∈ fields := by
  induction fields with
  | nil =>
      change field ∈ [(key, value)] at member
      cases member with
      | head => exact .inl rfl
      | tail _ impossible => exact nomatch impossible
  | cons head rest ih =>
      rcases head with ⟨priorKey, priorValue⟩
      change field ∈ (match Purelib.Data.String.compare key priorKey with
        | .lt => (key, value) :: (priorKey, priorValue) :: rest
        | .eq => (key, value) :: rest
        | .gt => (priorKey, priorValue) :: insertField key value rest) at member
      cases ordered : Purelib.Data.String.compare key priorKey with
      | lt =>
          rw [ordered] at member
          cases member with
          | head => exact .inl rfl
          | tail _ prior => exact .inr prior
      | eq =>
          rw [ordered] at member
          cases member with
          | head => exact .inl rfl
          | tail _ prior => exact .inr (.tail _ prior)
      | gt =>
          rw [ordered] at member
          cases member with
          | head => exact .inr (.head _)
          | tail _ prior =>
              match ih prior with
              | .inl inserted => exact .inl inserted
              | .inr old => exact .inr (.tail _ old)

/-- Every canonical field is one of the original raw object pairs.

The normalization accumulator starts empty. Each insertion contributes the
current pair or preserves a pair from the accumulator. -/
private theorem canonicalMember
    {field : String × Json} {fields : List (String × Json)}
    (member : field ∈ objectFields fields) : field ∈ fields := by
  match loopMember fields [] member with
  | .inl original => exact original
  | .inr impossible => exact nomatch impossible
where
  /-- Attribute a normalized pair to the remaining input or the retained accumulator. -/
  loopMember (remaining retained : List (String × Json))
      (member : field ∈ objectFields.loop remaining retained) :
      field ∈ remaining ∨ field ∈ retained := by
    induction remaining generalizing retained with
    | nil => exact .inr member
    | cons head rest ih =>
        rcases head with ⟨key, value⟩
        have inner := ih (insertField key value retained) member
        match inner with
        | .inl next => exact .inl (.tail _ next)
        | .inr selected =>
            match insertFieldMember key value retained selected with
            | .inl original =>
                exact .inl (original ▸ .head _)
            | .inr prior => exact .inr prior

/-- A canonical field value is strictly shallower than its original JSON object.

This bound applies to the exact pair retained by normalization, including the
final occurrence when an original key repeats. -/
public theorem depthObjectField {field : String × Json} {fields : List (String × Json)}
    (member : field ∈ objectFields fields) : field.2.depth < (.obj fields : Json).depth := by
  change field.2.depth < Nat.succ (objectDepth fields 0)
  exact Nat.lt_succ_of_le ((objectDepthBound fields 0).2 field (canonicalMember member))

/-- Construct a JSON object from a finite sequence of named values.

For distinct keys, input order does not affect the resulting canonical fields.
Repeated keys retain the last input value under the original key bytes. -/
@[expose] public def mkObj (fields : List (String × Json)) : Json :=
  .obj (objectFields fields)

/-- Look up the last retained value of a key in a finite field list.

Scanning the complete list makes lookup agree with object construction even for
object values assembled directly with repeated or unsorted fields. -/
@[expose] public def findField (key : String) : List (String × Json) → Option Json
  | [] => none
  | (priorKey, priorValue) :: rest =>
      match findField key rest with
      | some value => some value
      | none =>
          match Purelib.Data.String.compare key priorKey with
          | .eq => some priorValue
          | .lt => none
          | .gt => none

/-- Read an object field, returning JSON null when the field is absent.

This preserves the existing decoder convention: missing optional fields become
none through the null codec; missing required fields fail their own scalar codec. -/
@[expose] public def getObjValD (json : Json) (key : String) : Json :=
  match json with
  | .obj fields =>
      match findField key fields with
      | some value => value
      | none => .null
  | .null => .null
  | .bool _ => .null
  | .num _ => .null
  | .str _ => .null
  | .arr _ => .null

/-- Recognize exactly the null JSON constructor.

Recognition reads only the displayed constructor. Every scalar, array and object
value returns false without inspecting its retained data. -/
@[expose] public def isNull : Json → Bool
  | .null => true
  | .bool _ => false
  | .num _ => false
  | .str _ => false
  | .arr _ => false
  | .obj _ => false

set_option backward.match.sparseCases false in
/-- Read the retained string, with the original scalar mismatch diagnostic.

String values return their original valid UTF-8 byte owner. Every other
constructor returns the exact original String mismatch diagnostic. -/
@[expose] public def getStr? : Json → Except String String
  | .str value => .ok value
  | _ => .error "String expected"

set_option backward.match.sparseCases false in
/-- Read the retained Boolean, with the original scalar mismatch diagnostic.

Boolean values return their original truth value. Every other constructor
returns the exact original Bool mismatch diagnostic. -/
@[expose] public def getBool? : Json → Except String Bool
  | .bool value => .ok value
  | _ => .error "Bool expected"

set_option backward.match.sparseCases false in
/-- Read the original decimal-number representation without normalizing its scale.

Every numeric constructor returns its exact retained mantissa and exponent.
Other JSON constructors return the original numeric mismatch diagnostic. -/
@[expose] public def getNum? : Json → Except String Lean.JsonNumber
  | .num value => .ok value
  | _ => .error "number expected"

set_option backward.match.sparseCases false in
/-- Decode the original natural-number JSON representation.

The original decimal-number codec rejects negative values and positive decimal
scales. Other JSON constructors retain the original scalar mismatch diagnostic. -/
@[expose] public def getNat? : Json → Except String Nat
  | .num value => Number.getNat? value
  | _ => .error "Natural number expected"

set_option backward.match.sparseCases false in
/-- Decode the original integer JSON representation.

Exponent-zero records retain their original signed mantissa. Positive decimal
scales and other JSON constructors retain the original mismatch diagnostic. -/
@[expose] public def getInt? : Json → Except String Int
  | .num value => Number.getInt? value
  | _ => .error "Integer expected"

set_option backward.match.sparseCases false in
/-- Read an ordered JSON array, with the original constructor mismatch diagnostic.

Array values return their exact retained entry array without rebuilding it.
Every other constructor returns the original array mismatch diagnostic. -/
@[expose] public def getArr? : Json → Except String (Array Json)
  | .arr values => .ok values
  | _ => .error "array expected"

set_option backward.match.sparseCases false in
/-- Read a finite object's canonical retained fields.

The fields use last-occurrence-wins insertion and increasing UTF-8 key order.
Other constructors retain the original object mismatch diagnostic. -/
@[expose] public def getObj? : Json → Except String (List (String × Json))
  | .obj fields => .ok (objectFields fields)
  | _ => .error "object expected"

set_option backward.match.sparseCases false in
/-- Read a retained object property or identify its missing key.

Lookup consumes the original field list and selects its final occurrence. A
non-object retains the original object mismatch diagnostic. -/
@[expose] public def getObjVal? (value : Json) (key : String) : Except String Json :=
  match value with
  | .obj fields =>
      match findField key fields with
      | some entry => .ok entry
      | none => .error s!"property not found: {key}"
  | _ => .error "object expected"

/-- Natural values retain the original decimal mantissa and exponent zero.

The coercion uses Lean.JsonNumber.fromNat directly. It introduces no decimal
normalization or change to the retained natural value. -/
public instance : Coe Nat Json := ⟨fun value => .num (Lean.JsonNumber.fromNat value)⟩
/-- Integer values retain the original signed mantissa and exponent zero.

The coercion uses Lean.JsonNumber.fromInt directly. It introduces no decimal
normalization or change to the retained signed value. -/
public instance : Coe Int Json := ⟨fun value => .num (Lean.JsonNumber.fromInt value)⟩
/-- Strings retain their original valid UTF-8 byte owner.

The coercion stores the exact original String value. Its byte array and
validity certificate are not rebuilt or decoded. -/
public instance : Coe String Json := ⟨Json.str⟩
/-- Booleans retain their original scalar truth value.

The coercion stores the exact supplied Boolean in the displayed constructor.
It introduces no encoding or interpretation step. -/
public instance : Coe Bool Json := ⟨Json.bool⟩
/-- Natural literals retain the original decimal mantissa and exponent zero.

The literal instance uses Lean.JsonNumber.fromNat directly. The original
value and exponent-zero convention are retained without normalization. -/
public instance : OfNat Json value := ⟨.num (Lean.JsonNumber.fromNat value)⟩
/-- The default finite JSON value is null.

The instance supplies the displayed null constructor. No scalar, array, object
or retained owner is selected to provide the default. -/
public instance : Inhabited Json := ⟨.null⟩

/-- Reading a valid index of an original array selects a member of its entries. -/
private theorem arrayEntryMember {entries : Array Json} {index : Nat} (bound : index < entries.size) :
    entries[index]'bound ∈ entries.toList := by
  cases entries with
  | mk values => exact listEntryMember values index bound
where
  /-- Read membership directly from the original list and its valid position. -/
  listEntryMember : (values : List Json) → (index : Nat) → (bound : index < values.length) →
      values[index]'bound ∈ values
    | [], _, bound => nomatch bound
    | _ :: _, 0, _ => .head _
    | head :: tail, index + 1, bound =>
        .tail head (listEntryMember tail index (Nat.le_of_succ_le_succ bound))

/-- Compare equal-length arrays from their last original position to their first.

The remaining count supplies both valid positions. The selected comparison can
stop at the first unequal entry in that traversal order. -/
@[specialize] private def compareArrayEntries (left : Array Json)
    (compare : (index : Nat) → (bound : index < left.size) → Bool) :
    (remaining : Nat) → remaining ≤ left.size → Bool
  | 0, _ => true
  | index + 1, bound =>
      compare index bound &&
        compareArrayEntries left compare index (Nat.le_trans (Nat.le_add_right index 1) bound)

/-- Check canonical fields in their original list order with a membership witness. -/
@[specialize] private def compareObjectFields (fields : List (String × Json))
    (compare : (field : String × Json) → field ∈ fields → Bool) :
    (rest : List (String × Json)) → (∀ field ∈ rest, field ∈ fields) → Bool
  | [], _ => true
  | field :: tail, original =>
      compare field (original field (.head _)) &&
        compareObjectFields fields compare tail (fun field member => original field (.tail _ member))

set_option backward.match.sparseCases false in
/-- Compare finite JSON data by its original scalar and container representations.

The left value's depth bounds every recursive comparison. Arrays read their
original indexed entries, and objects compare each canonical key and its final
value against the original lookup result on the right. -/
private def beqWithin (fuel : Nat) (left right : Json) (bound : left.depth ≤ fuel) : Bool :=
  match fuel with
  | 0 => False.elim (Nat.not_lt_of_ge bound (depthPositive left))
  | fuel + 1 =>
    match left, right with
    | .null, .null => true
    | .bool first, .bool second => first == second
    | .num first, .num second => Number.beq first second
    | .str first, .str second => Purelib.Data.String.beq first second
    | .arr first, .arr second =>
        if sameSize : first.size = second.size then
          compareArrayEntries first
            (fun index valid =>
              beqWithin fuel (first[index]'valid) (second[index]'(sameSize ▸ valid))
                (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (depthArray (arrayEntryMember valid)) bound)))
            first.size (Nat.le_refl first.size)
        else false
    | .obj first, .obj second =>
        let canonical := objectFields first
        let otherFields := objectFields second
        canonical.length == otherFields.length &&
          compareObjectFields canonical
            (fun field member =>
              match findField field.1 otherFields with
              | none => false
              | some other => beqWithin fuel field.2 other
                  (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (depthObjectField member) bound)))
            canonical (fun _ member => member)
    | _, _ => false
termination_by structural fuel

/-- Use the original left value's depth throughout a JSON comparison. -/
private def beq (left right : Json) : Bool :=
  beqWithin left.depth left right (Nat.le_refl left.depth)

/-- JSON Boolean comparison retains ordered arrays and canonical object fields.

The original left value supplies the depth bound, and object comparison ignores
insertion order while retaining each final key value. -/
public instance : BEq Json where
  beq := private beq

end Json
end Purelib.Data
