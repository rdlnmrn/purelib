module

import Purelib.Data.Nat.Decimal
import Purelib.Data.Int.Decimal
import Init.Data.Repr
import Init.Data.String.Defs

namespace TestPurelib.Data.Nat.Decimal.Readback

/-- The public natural readback applies without importing private Core bodies. -/
example (value : Nat) : Purelib.Data.Nat.Decimal.repr value =
    String.ofList (Nat.toDigits 10 value) :=
  Purelib.Data.Nat.Decimal.repr_eq value

/-- The public byte readback applies at its exact expanded logical target. -/
example (value : Nat) : (Purelib.Data.Nat.Decimal.repr value).toByteArray =
    (String.ofList (Nat.toDigits 10 value)).toByteArray :=
  Purelib.Data.Nat.Decimal.repr_bytes value

/-- The signed nonnegative readback retains the same original natural magnitude. -/
example (value : Nat) : (Purelib.Data.Int.Decimal.repr (Int.ofNat value)).toByteArray =
    (String.ofList (Nat.toDigits 10 value)).toByteArray :=
  Purelib.Data.Int.Decimal.toByteArray_ofNat value

/-- The signed successor readback retains the exact prefix and successor magnitude. -/
example (value : Nat) : (Purelib.Data.Int.Decimal.repr (Int.negSucc value)).toByteArray =
    "-".toByteArray ++ (String.ofList (Nat.toDigits 10 (Nat.succ value))).toByteArray :=
  Purelib.Data.Int.Decimal.toByteArray_negSucc value

end TestPurelib.Data.Nat.Decimal.Readback
