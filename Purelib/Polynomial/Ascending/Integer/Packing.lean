module

public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Algebra.Ring.Int
import Init.Data.Nat.Bitwise.Basic
import Purelib.Data.Int.Division
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Data.Nat.BitWidth
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Multiplication
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Exact integer coefficient packing -/

namespace Purelib.Polynomial.Ascending.Integer.Basic.Packing

open Purelib.Data
open Purelib.Data.Int

attribute [local instance 1100] Purelib.Algebra.Ring.Int.commRing

/-- The original finite table evaluated at an integer radix. -/
private def pack (radix : Int) : List Int → Int
  | [] => 0
  | head :: tail => head + radix * pack radix tail

/-- Packed integer tables use the original polynomial evaluation. -/
private theorem pack_eq (radix : Int) : ∀ entries : List Int, pack radix entries = eval entries radix
  | [] => rfl
  | head :: tail => by
    rw [pack, eval_cons, pack_eq radix tail]
    rfl

/-- A concatenated table shifts the second original table by the first table's length. -/
private theorem pack_append (radix : Int) (first last : List Int) :
    pack radix (first ++ last) = pack radix first + radix ^ first.length * pack radix last := by
  induction first with
  | nil =>
    change pack radix last = 0 + radix ^ 0 * pack radix last
    rw [pow_zero, one_mul, zero_add]
  | cons head tail ih =>
    change head + radix * pack radix (tail ++ last) =
      head + radix * pack radix tail + radix ^ (tail.length + 1) * pack radix last
    rw [ih, pow_succ]
    ring1

/-- A table of signed digits with room on both sides fits below half of its whole block radix. -/
private theorem pack_small (radix : Nat) (positive : 0 < radix) :
    ∀ (entries : List Int), (∀ entry ∈ entries, 2 * entry.natAbs < radix) →
      2 * (pack (radix : Int) entries).natAbs < radix ^ entries.length
  | [], _ => by exact Nat.zero_lt_one
  | head :: tail, bounds => by
    have headBound := bounds head (.head tail)
    have tailBound := pack_small radix positive tail (fun entry mem => bounds entry (.tail head mem))
    change 2 * (head + (radix : Int) * pack (radix : Int) tail).natAbs < radix ^ (tail.length + 1)
    have step := Nat.mul_le_mul_left 2 (Arithmetic.natAbs_add_le head ((radix : Int) * pack (radix : Int) tail))
    rw [Arithmetic.natAbs_mul] at step
    change 2 * (head + (radix : Int) * pack (radix : Int) tail).natAbs ≤
      2 * (head.natAbs + radix * (pack (radix : Int) tail).natAbs) at step
    apply Nat.lt_of_le_of_lt step
    rw [Nat.mul_add, Nat.mul_left_comm 2 radix, Nat.pow_succ, Nat.mul_comm _ radix]
    calc
      _ < radix + radix * (2 * (pack (radix : Int) tail).natAbs) := Nat.add_lt_add_right headBound _
      _ = radix * (2 * (pack (radix : Int) tail).natAbs + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left radix tailBound

/-- A positive radix recovers its quotient from an explicit signed block with bounded remainder. -/
private theorem quotient_eq (divisor : Nat) (positive : 0 < divisor) (first last : Int)
    (nonnegative : 0 ≤ first) (bounded : first < (divisor : Int)) :
    (first + (divisor : Int) * last) / (divisor : Int) = last := by
  let den : Int := divisor
  let value := first + den * last
  let quotient := value / den
  have denNonnegative : 0 ≤ den := Int.natCast_nonneg _
  have originalLower : den * quotient ≤ value := Division.mul_ediv_self_le value positive
  have originalUpper : value < den * quotient + den := Division.lt_mul_ediv_self_add value positive
  have expectedLower : den * last ≤ value := by
    have step := Int.add_le_add_right nonnegative (den * last)
    rw [Arithmetic.zero_add] at step
    exact step
  have expectedUpper : value < den * last + den := by
    have step := Int.add_lt_add_right bounded (den * last)
    rw [Arithmetic.add_comm den (den * last)] at step
    exact step
  apply Order.le_antisymm
  · apply Order.le_of_not_lt
    intro tooLarge
    have multiple := Order.mul_le_mul_of_nonneg_left (show last + 1 ≤ quotient from tooLarge) denNonnegative
    rw [show den * (last + 1) = den * last + den by ring1] at multiple
    exact (Order.lt_iff_le_and_not_ge.mp expectedUpper).2 (Int.le_trans multiple originalLower)
  · apply Order.le_of_not_lt
    intro tooSmall
    have multiple := Order.mul_le_mul_of_nonneg_left (show quotient + 1 ≤ last from tooSmall) denNonnegative
    rw [show den * (quotient + 1) = den * quotient + den by ring1] at multiple
    exact (Order.lt_iff_le_and_not_ge.mp originalUpper).2 (Int.le_trans multiple expectedLower)

/-- A positive interval midpoint offset shifts the packed block by one signed half. -/
private theorem paid_offset (value bound half : Int) (twice : 2 * half = bound)
    (small : (2 : Int) * (value.natAbs : Int) < bound) : 0 ≤ value + half ∧ value + half < bound := by
  cases value with
  | ofNat value =>
    change 2 * (value : Int) < bound at small
    change 0 ≤ (value : Int) + half ∧ (value : Int) + half < bound
    have nonnegative : (0 : Int) ≤ (value : Int) := Int.natCast_nonneg _
    constructor <;> omega0
  | negSucc value =>
    change 2 * ((value + 1 : Nat) : Int) < bound at small
    change 0 ≤ -((value + 1 : Nat) : Int) + half ∧ -((value + 1 : Nat) : Int) + half < bound
    have nonnegative : (0 : Int) ≤ ((value + 1 : Nat) : Int) := Int.natCast_nonneg _
    constructor <;> omega0

/-- Halving a natural quotient doubles its same original positive divisor. -/
private theorem half_div (value divisor : Nat) (positive : 0 < divisor) :
    value / divisor / 2 = value / (divisor * 2) := by
  let coarse := value / divisor
  let fine := coarse / 2
  let bit := coarse % 2
  let tail := value % divisor
  have original : value = divisor * coarse + tail :=
    (Nat.Division.mod_add_div value divisor).symm.trans (Nat.add_comm _ _)
  have half : coarse = bit + 2 * fine := (Nat.Division.mod_add_div coarse 2).symm
  have restSmall : divisor * bit + tail < divisor * 2 := by
    calc
      _ < divisor * bit + divisor := Nat.add_lt_add_left (Nat.mod_lt _ positive) _
      _ = divisor * (bit + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ (by decide : 0 < 2))
  have decomposition : value = divisor * 2 * fine + (divisor * bit + tail) := by
    calc
      _ = divisor * coarse + tail := original
      _ = divisor * (bit + 2 * fine) + tail := congrArg (fun quotient => divisor * quotient + tail) half
      _ = _ := by ring1
  change fine = value / (divisor * 2)
  rw [decomposition, Nat.Division.mul_add_div (Nat.mul_pos positive (by decide : 0 < 2)),
    Nat.Division.div_eq_of_lt restSmall, Nat.add_zero]

/-- The pinned natural binary shift computes the original quotient by a power of two. -/
private theorem natural_shift (value : Nat) : ∀ width : Nat, value >>> width = value / 2 ^ width
  | 0 => (Nat.Division.div_one _).symm
  | width + 1 => by
    rw [Nat.shiftRight_succ, natural_shift value width, Nat.pow_succ]
    exact half_div value _ (Nat.two_pow_pos _)

/-- The pinned signed binary shift retains Euclidean division, including for negative dividends. -/
private theorem signed_shift (value : Int) (width : Nat) :
    value >>> width = value / ((2 ^ width : Nat) : Int) := by
  have positive : 0 < (2 ^ width : Nat) := Nat.two_pow_pos _
  cases shape : (2 ^ width : Nat) with
  | zero =>
    rw [shape] at positive
    exact (Nat.not_lt_zero _ positive).elim
  | succ divisor =>
    cases value with
    | ofNat value =>
      change Int.ofNat (value >>> width) = Int.ofNat (value / (divisor + 1))
      rw [natural_shift, shape]
    | negSucc value =>
      change Int.negSucc (value >>> width) = Int.negSucc (value / (divisor + 1))
      rw [natural_shift, shape]

/-- The signed left shift multiplies by its positive binary radix for both integer signs. -/
private theorem signed_left (value : Int) (width : Nat) :
    value <<< width = value * ((2 ^ width : Nat) : Int) := by
  cases value with
  | ofNat value =>
    change Int.ofNat (value <<< width) = Int.ofNat (value * 2 ^ width)
    rw [Nat.shiftLeft_eq]
  | negSucc value =>
    change Int.negSucc (((value + 1) <<< width) - 1) = Int.negOfNat ((value + 1) * 2 ^ width)
    rw [Nat.shiftLeft_eq]
    have positive : 0 < (value + 1) * 2 ^ width := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.two_pow_pos _)
    cases shape : (value + 1) * (2 ^ width) with
    | zero =>
      rw [shape] at positive
      exact (Nat.not_lt_zero _ positive).elim
    | succ result => rfl

/-- Read a packed signed polynomial by successively halving the original coefficient positions. -/
private def unpack (width : Nat) : Nat → Int → Nat → List Int
  | 0, value, entries => if entries = 0 then [] else [value]
  | _ + 1, _, 0 => []
  | _ + 1, value, 1 => [value]
  | depth + 1, value, n + 2 =>
    let length := n + 2
    let lowLength := length / 2
    let shift := width * lowLength
    let halfRadix : Nat := 1 <<< (shift - 1)
    let high := (value + (halfRadix : Int)) >>> shift
    let low := value - (high <<< shift)
    unpack width depth low lowLength ++ unpack width depth high (length - lowLength)

/-- The shifted readback splits two original coefficient words at their exact retained boundary. -/
private theorem split_pack (width : Nat) (positive : 0 < width) (first last : List Int)
    (nonempty : 0 < first.length) (bounds : ∀ entry ∈ first, 2 * entry.natAbs < 2 ^ width) :
    let shift := width * first.length
    let value := pack ((2 ^ width : Nat) : Int) (first ++ last)
    let halfRadix : Nat := 1 <<< (shift - 1)
    let high := (value + (halfRadix : Int)) >>> shift
    high = pack ((2 ^ width : Nat) : Int) last ∧
      value - (high <<< shift) = pack ((2 ^ width : Nat) : Int) first := by
  let shift := width * first.length
  let lo := pack ((2 ^ width : Nat) : Int) first
  let hi := pack ((2 ^ width : Nat) : Int) last
  let half : Int := ↑(2 ^ (shift - 1) : Nat)
  let radix : Int := ↑(2 ^ shift : Nat)
  have shiftPositive : 0 < shift := Nat.mul_pos positive nonempty
  have twice : 2 * half = radix := by
    have steps : shift - 1 + 1 = shift := Nat.sub_add_cancel shiftPositive
    dsimp only [half, radix]
    rw [← steps, Nat.pow_succ, Int.natCast_mul, Arithmetic.mul_comm 2]
    rfl
  have radixPositive : 0 < (2 ^ shift : Nat) := Nat.two_pow_pos _
  have small := pack_small (2 ^ width) (Nat.two_pow_pos _) first bounds
  rw [← Nat.pow_mul] at small
  have signed : (2 : Int) * (lo.natAbs : Int) < radix := by
    have lifted := Order.natCast_lt_iff.mpr small
    rw [Int.natCast_mul] at lifted
    exact lifted
  have paid := paid_offset lo radix half twice signed
  have combined : pack ((2 ^ width : Nat) : Int) (first ++ last) = lo + radix * hi := by
    rw [pack_append, ← Int.natCast_pow, ← Nat.pow_mul]
  have high : (pack ((2 ^ width : Nat) : Int) (first ++ last) + half) / radix = hi := by
    rw [combined, show lo + radix * hi + half = (lo + half) + radix * hi by ring1]
    exact quotient_eq _ radixPositive (lo + half) hi paid.1 paid.2
  dsimp only
  rw [signed_left, signed_shift, Nat.shiftLeft_eq 1, Nat.one_mul]
  change (pack ((2 ^ width : Nat) : Int) (first ++ last) + half) / radix = hi ∧
    pack ((2 ^ width : Nat) : Int) (first ++ last) -
      ((pack ((2 ^ width : Nat) : Int) (first ++ last) + half) / radix) * radix = lo
  refine ⟨high, ?_⟩
  rw [high, combined]
  ring1

/-- Bounded unpacking reads every signed coefficient in its original ascending order. -/
private theorem unpack_pack (width : Nat) (positive : 0 < width) :
    ∀ (depth : Nat) (entries : List Int), entries.length ≤ 2 ^ depth →
      (∀ entry ∈ entries, 2 * entry.natAbs < 2 ^ width) →
      unpack width depth (pack ((2 ^ width : Nat) : Int) entries) entries.length = entries
  | 0, [], _, _ => rfl
  | 0, [head], _, _ => by
    change [head + (2 ^ width : Nat) * 0] = [head]
    rw [Int.mul_zero, Int.add_zero]
  | 0, head :: next :: tail, size, _ => by
    change tail.length + 2 ≤ 1 at size
    omega0
  | depth + 1, [], _, _ => rfl
  | depth + 1, [head], _, _ => by
    change [head + (2 ^ width : Nat) * 0] = [head]
    rw [Int.mul_zero, Int.add_zero]
  | depth + 1, head :: next :: tail, size, bounds => by
    let entries := head :: next :: tail
    let n := entries.length
    let cut := n / 2
    let first := entries.take cut
    let last := entries.drop cut
    have halves : first ++ last = entries := List.take_append_drop _ _
    have lowSize : first.length = cut := by
      exact List.Prefix.Take.length_take_of_le (Nat.div_le_self _ _)
    have highSize : last.length = n - cut := List.length_drop
    have nonempty : 0 < first.length := by
      rw [lowSize]
      change 0 < (tail.length + 2) / 2
      omega0
    have small : n ≤ 2 * 2 ^ depth := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact size
    have lowSmall : first.length ≤ 2 ^ depth := by
      rw [lowSize]
      dsimp only [cut]
      omega0
    have highSmall : last.length ≤ 2 ^ depth := by
      rw [highSize]
      dsimp only [cut]
      omega0
    have lowBounds (entry : Int) (mem : entry ∈ first) : 2 * entry.natAbs < 2 ^ width := by
      apply bounds
      change entry ∈ entries
      rw [← halves]
      exact List.mem_append_left _ mem
    have highBounds (entry : Int) (mem : entry ∈ last) : 2 * entry.natAbs < 2 ^ width := by
      apply bounds
      change entry ∈ entries
      rw [← halves]
      exact List.mem_append_right _ mem
    have split := split_pack width positive first last nonempty lowBounds
    dsimp only at split
    rw [halves, lowSize] at split
    unfold unpack
    let half : Nat := 1 <<< (width * cut - 1)
    let all := pack ((2 ^ width : Nat) : Int) entries
    let high := (all + (half : Int)) >>> (width * cut)
    change unpack width depth (all - (high <<< (width * cut))) cut ++
      unpack width depth high (n - cut) = entries
    have lowPart := split.2
    rw [split.1] at lowPart
    dsimp only [high, all, half]
    rw [split.1, lowPart]
    rw [← highSize, ← lowSize, unpack_pack width positive depth first lowSmall lowBounds,
      unpack_pack width positive depth last highSmall highBounds]
    exact halves

/-- Decode a complete finite signed table of known length at its supplied power-of-two radix. -/
public def decode (width : Nat) (value : Int) (length : Nat) : List Int :=
  unpack width (Nat.BitWidth.natWidth length) value length

/-- Decoding an original integer evaluation recovers all the original positions, including zero tails. -/
public theorem decode_eval (width : Nat) (positive : 0 < width) (entries : List Int)
    (bounds : ∀ entry ∈ entries, 2 * entry.natAbs < 2 ^ width) :
    decode width (eval entries ((2 ^ width : Nat) : Int)) entries.length = entries := by
  unfold decode
  rw [← pack_eq]
  apply unpack_pack width positive _ entries _ bounds
  exact Nat.le_of_lt (Nat.BitWidth.lt_two_pow_natWidth entries.length)

/-- Evaluate a signed table at a binary radix by recursively joining adjacent
coefficient blocks.

The split index counts the low coefficients, so the high block is shifted
by exactly that many binary coefficient widths. -/
private def encodeAt (width : Nat) : Nat → List Int → Int
  | _, [] => 0
  | _, [entry] => entry
  | 0, first :: second :: tail => pack ((2 ^ width : Nat) : Int) (first :: second :: tail)
  | depth + 1, first :: second :: tail =>
    let entries := first :: second :: tail
    let size := entries.length / 2
    let low := encodeAt width depth (entries.take size)
    let high := encodeAt width depth (entries.drop size)
    low + (high <<< (width * size))

/-- The split encoder retains the original evaluation at every depth. -/
private theorem encodeAt_eq (width : Nat) :
    ∀ (depth : Nat) (entries : List Int), encodeAt width depth entries = pack ((2 ^ width : Nat) : Int) entries
  | 0, [] => rfl
  | 0, [entry] => by
    change entry = entry + ((2 ^ width : Nat) : Int) * 0
    rw [Int.mul_zero, Int.add_zero]
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [entry] => by
    change entry = entry + ((2 ^ width : Nat) : Int) * 0
    rw [Int.mul_zero, Int.add_zero]
  | depth + 1, first :: second :: tail => by
    let entries := first :: second :: tail
    let size := entries.length / 2
    let low := entries.take size
    let high := entries.drop size
    change encodeAt width depth low + (encodeAt width depth high <<< (width * size)) = _
    rw [encodeAt_eq width depth low, encodeAt_eq width depth high, signed_left]
    have lengthLow : low.length = size := List.Prefix.Take.length_take_of_le (Nat.div_le_self _ _)
    have joined : low ++ high = entries := List.take_append_drop _ _
    have original := pack_append ((2 ^ width : Nat) : Int) low high
    rw [joined, lengthLow, ← Int.natCast_pow, ← Nat.pow_mul] at original
    rw [original, Int.Arithmetic.mul_comm]

/-- Encode at the depth covering the original finite table. -/
private def encode (width : Nat) (entries : List Int) : Int :=
  encodeAt width (Nat.BitWidth.natWidth entries.length) entries

/-- Binary-radix encoding is the original ascending integer evaluation. -/
private theorem encode_eval (width : Nat) (entries : List Int) :
    encode width entries = eval entries ((2 ^ width : Nat) : Int) := by
  unfold encode
  rw [encodeAt_eq, pack_eq]

/-- Sum of the integer coefficient magnitudes in the original table. -/
private def magnitude : List Int → Nat
  | [] => 0
  | coefficient :: more => coefficient.natAbs + magnitude more

/-- The total magnitude bounds each retained coefficient. -/
private theorem natAbs_le_magnitude {coefficient : Int} {entries : List Int} (member : coefficient ∈ entries) :
    coefficient.natAbs ≤ magnitude entries := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
    cases member with
    | head => exact Nat.le_add_right _ _
    | tail _ member => exact (ih member).trans (Nat.le_add_left _ _)

/-- Scaling one table multiplies its uniform coefficient bound by the scalar magnitude. -/
private theorem scale_magnitude (scalar : Int) (entries : List Int) (bound : Nat)
    (bounded : ∀ entry ∈ entries, entry.natAbs ≤ bound) :
    ∀ entry ∈ Certificate.scale scalar entries, entry.natAbs ≤ scalar.natAbs * bound := by
  induction entries with
  | nil => intro entry member; cases member
  | cons head tail ih =>
    intro entry member
    change entry ∈ scalar * head :: Certificate.scale scalar tail at member
    cases member with
    | head =>
      rw [Arithmetic.natAbs_mul]
      exact Nat.mul_le_mul_left _ (bounded head (.head tail))
    | tail _ member => exact ih (fun entry inside => bounded entry (.tail head inside)) entry member

/-- Padded addition adds the two original uniform coefficient bounds. -/
private theorem add_magnitude (left right : List Int) (a b : Nat)
    (leftBound : ∀ entry ∈ left, entry.natAbs ≤ a) (rightBound : ∀ entry ∈ right, entry.natAbs ≤ b) :
    ∀ entry ∈ Certificate.add left right, entry.natAbs ≤ a + b := by
  induction left generalizing right with
  | nil => exact fun entry member => (rightBound entry member).trans (Nat.le_add_left _ _)
  | cons head tail ih =>
    cases right with
    | nil => exact fun entry member => (leftBound entry member).trans (Nat.le_add_right _ _)
    | cons other more =>
      intro entry member
      change entry ∈ (head + other) :: Certificate.add tail more at member
      cases member with
      | head =>
        exact (Arithmetic.natAbs_add_le _ _).trans
          (Nat.add_le_add (leftBound head (.head tail)) (rightBound other (.head more)))
      | tail _ member =>
        exact ih more (fun entry inside => leftBound entry (.tail head inside))
          (fun entry inside => rightBound entry (.tail other inside)) entry member

/-- Convolution bounds every signed coefficient by the left magnitude times a right coefficient bound. -/
private theorem mul_magnitude (left right : List Int) (bound : Nat)
    (bounded : ∀ entry ∈ right, entry.natAbs ≤ bound) :
    ∀ entry ∈ Certificate.mul left right, entry.natAbs ≤ magnitude left * bound := by
  induction left with
  | nil => intro entry member; cases member
  | cons head tail ih =>
    intro entry member
    change entry ∈ Certificate.add (Certificate.scale head right) (0 :: Certificate.mul tail right) at member
    change entry.natAbs ≤ (head.natAbs + magnitude tail) * bound
    rw [Nat.Multiplication.right_distrib]
    apply add_magnitude _ _ _ _ (scale_magnitude head right bound bounded) _ entry member
    intro digit retained
    cases retained with
    | head => exact Nat.zero_le _
    | tail _ inside => exact ih digit inside

/-- Padded sums have the length of the longer input. -/
private theorem add_length (left right : List Int) :
    (Certificate.add left right).length = max left.length right.length := by
  induction left generalizing right with
  | nil => exact (Nat.Order.zero_max _).symm
  | cons head tail ih =>
    cases right with
    | nil => exact (Nat.Order.max_zero _).symm
    | cons other more =>
      change (Certificate.add tail more).length + 1 = max (tail.length + 1) (more.length + 1)
      rw [ih]
      exact (Nat.Order.succ_max_succ tail.length more.length).symm

/-- Scaling retains every original coefficient position. -/
private theorem scale_length (scalar : Int) (entries : List Int) :
    (Certificate.scale scalar entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    change (Certificate.scale scalar tail).length + 1 = tail.length + 1
    rw [ih]

/-- The fixed product length includes the original convolution's final zero when the right factor is empty. -/
private def productLength (left right : List Int) : Nat :=
  match left with
  | [] => 0
  | _ :: tail => tail.length + max 1 right.length

/-- The exact finite convolution does not need to be evaluated to obtain its length. -/
private theorem productLength_eq (left right : List Int) :
    (Certificate.mul left right).length = productLength left right := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    rw [Certificate.mul, add_length, scale_length, List.length_cons, ih]
    cases tail with
    | nil =>
      rw [productLength, productLength, List.length_nil, Nat.zero_add]
      exact (Nat.Order.max_comm _ _).trans (Nat.zero_add _).symm
    | cons other more =>
      let longer := max 1 right.length
      change max right.length (more.length + longer + 1) = more.length + 1 + longer
      have larger : right.length ≤ more.length + longer + 1 :=
        (Nat.Order.le_max_right 1 right.length).trans
          ((Nat.le_add_left longer more.length).trans (Nat.le_add_right _ 1))
      rw [Nat.max_eq_right larger, Nat.add_right_comm]

/-- Multiply two integer coefficient tables by one packed integer product and exact signed decoding.

The original output length and a strict signed coefficient bound are computed
from the two input lists, including the original convolution's zero tails. -/
public def multiply (left right : List Int) : List Int :=
  let width := Nat.BitWidth.natWidth (2 * (magnitude left * magnitude right))
  decode width (encode width left * encode width right) (productLength left right)

/-- Integer packing returns exactly the original ascending coefficient convolution. -/
public theorem multiply_eq (left right : List Int) : multiply left right = Certificate.mul left right := by
  unfold multiply
  let limit := 2 * (magnitude left * magnitude right)
  let width := Nat.BitWidth.natWidth limit
  change decode width (encode width left * encode width right) (productLength left right) = Certificate.mul left right
  rw [encode_eval, encode_eval, ← eval_mul, ← productLength_eq]
  apply decode_eval width (Nat.BitWidth.natWidth_positive limit)
  intro entry present
  exact (Nat.mul_le_mul_left 2 (mul_magnitude left right (magnitude right)
    (fun digit inside => natAbs_le_magnitude inside) entry present)).trans_lt
    (Nat.BitWidth.lt_two_pow_natWidth limit)

end Purelib.Polynomial.Ascending.Integer.Basic.Packing
