module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Topology.Knot.Closure.Basic
import Purelib.Data.Fin.Bijection.Iteration

public import Purelib.Topology.Knot.Braid.PositiveBand.Basic
public import Purelib.Topology.Knot.Braid.Word.Power
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Knot.Braid.Word.Writhe
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Topology.Knot.Braid.Basic
meta import Purelib.Elab.Deriving.Repr

open Purelib.Data.Fin.Bijection.Basic

open Purelib.Topology.Knot

section
@[expose] public section

/-!
# Finite torus braids

This file constructs the positive braid
`(σ₁ · … · σₚ₋₁)^q` as an executable finite word on `p`
strands.  It is the combinatorial braid predicted for the algebraic
singularity `z^p = w^q`.  The construction exposes exact crossing count,
writhe, and endpoint permutation iteration without invoking a completed
curve or a topological quotient.
-/

namespace Purelib.Topology.Knot.Torus.Basic

open Purelib.Topology.Knot.Braid

/-! ## The algebraic torus-link model -/

set_option genInjectivity false in
/-- Positive integral exponents for the finite singularity model `z^p = w^q`. -/
structure PowerSingularity where
  /-- The positive strand exponent in the power singularity. -/ p : Nat
  /-- The positive band-repetition exponent in the power singularity. -/ q : Nat
  /-- The strand exponent is strictly positive. -/ pPositive : 0 < p
  /-- The repetition exponent is strictly positive. -/ qPositive : 0 < q

constructive_injectivity PowerSingularity

derive_exposed_repr PowerSingularity

namespace PowerSingularity

section
open Purelib.Topology.Knot
/-- The braid `(σ₁…σₚ₋₁)^q` predicted by the singularity. -/
def braidWord (singularity : PowerSingularity) :
  Word singularity.p :=
  Word.repeatWord (PositiveBand.Basic.positiveBand singularity.p) singularity.q

/-- Close the repeated positive band on its retained number of strands. -/
def closure (singularity : PowerSingularity) :
  Braid.Closure :=
  { strands := singularity.p
    word := singularity.braidWord }

end

section
open Purelib.Topology.Knot
open Purelib.Topology.Knot.Torus.Basic
/-- The torus braid has q times (p minus one) generator occurrences. -/
@[simp] theorem braidWord_length (singularity :
  PowerSingularity) :
    singularity.braidWord.length = singularity.q * (singularity.p - 1) := by
  simp only [braidWord, Word.repeatWord_length, PositiveBand.Basic.positiveBand_length, -eq_self,
    -iff_self]
  rfl

/-- The torus braid writhe is q times (p minus one). -/
@[simp] theorem braidWord_writhe (singularity :
  PowerSingularity) :
    singularity.braidWord.writhe =
      (singularity.q : Int) * (singularity.p - 1 : Nat) := by
  simp only [braidWord, Word.repeatWord_writhe, PositiveBand.Basic.positiveBand_writhe, -eq_self,
    -iff_self]
  rfl

end

open Purelib.Topology.Knot in
/-- The torus closure acts by q iterations of its positive band permutation. -/
theorem closure_permutation (singularity :
  PowerSingularity)
    (index : Fin singularity.p) :
    singularity.closure.permutation.forward index =
      Data.Fin.Bijection.iterateForward
        (PositiveBand.Basic.positiveBand singularity.p).permutation singularity.q index := by
  exact Word.repeatWord_permutation (PositiveBand.Basic.positiveBand singularity.p)
    singularity.q index

end PowerSingularity

end Purelib.Topology.Knot.Torus.Basic

end

section
@[expose] public section

namespace Purelib.Topology.Knot.Torus.Basic

/-! ## Finite integer polynomials -/

/-! ## Semigroup Alexander candidate -/

/-- The natural number (p minus one) times (q minus one).

Natural subtraction is used for arbitrary input exponents; for positive coprime exponents this is the two-generator
conductor. -/
def conductor (p q : Nat) : Nat := (p - 1) * (q - 1)
end Purelib.Topology.Knot.Torus.Basic

end
