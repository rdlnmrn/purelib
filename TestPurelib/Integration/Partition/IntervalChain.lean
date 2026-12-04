module

import Purelib.Integration.Partition.Interval.Chain.Indexed
import Purelib.Integration.Partition.Interval.Coverage

/-! The indexed and coverage interfaces share the same original chain owner. -/

namespace TestPurelib.Integration.Partition.IntervalChain

open Purelib.Algebra
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition

/-- A retained cons chain exposes its original tail through the shared owner. -/
example {start finish : Rational} {first : Interval} {remaining : List Interval}
    (chain : Interval.Chain start finish (first :: remaining)) :
    Interval.Chain first.finish finish remaining :=
  chain.tail

/-- Indexed widths telescope along the original finite chain loaded with coverage. -/
example {count : Nat} (intervals : Fin count → Interval) {start finish : Rational}
    (chain : Interval.Chain start finish (List.ofFn intervals)) :
    FiniteSum.Fin.sumFin (fun index => (intervals index).finish - (intervals index).start) = finish - start :=
  Interval.Chain.sum_widths intervals chain

end TestPurelib.Integration.Partition.IntervalChain
