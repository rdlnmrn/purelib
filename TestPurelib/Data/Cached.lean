module

import Purelib.Data.Cached

/-! # Tests for `Purelib.Data.Cached`

Verify nominal cached-value construction, mapping, specification transport, and
exact value preservation.
-/

namespace TestPurelib.Data.Cached

open Purelib.Data

/-- `Cached.of` retains its value and reflexive specification equality. -/
private theorem of_example : (Cached.of (3 + 4)).value = 7 := rfl

/-- `Cached.map` applies a function to the retained value while tracking its specification. -/
private theorem map_example : ((Cached.of (2 + 3)).map (· * 4)).value = 20 := rfl

/-- `Cached.cast` transports the specification without changing the retained value. -/
private theorem cast_example :
    ((Cached.of (2 + 3)).cast (by decide : 2 + 3 = 5)).value = 5 := rfl

/-- `Cached.ofEq` records an explicit specification equality. -/
private theorem ofEq_example : (Cached.ofEq 6 (by decide : 6 = 2 * 3)).value = 6 := rfl

end TestPurelib.Data.Cached
