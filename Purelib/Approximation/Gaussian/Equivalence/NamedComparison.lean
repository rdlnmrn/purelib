module

public import Purelib.Approximation.Gaussian.Division.Prepared.Decision
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
public import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
meta import Purelib.Elab.ConstructiveInjectivity

/-! Operational agreement of two coherent Gaussian names or a quantified separation of their difference. -/

public section
namespace Purelib.Approximation.Gaussian.Equivalence

open Name.Coherent

/-- Equality of two original channels or their retained quantitative apart difference presentation. -/
inductive NamedComparison (first second : CoherentNamed) : Type 1 where
  /-- Both original channels have a computed operational agreement certificate. -/
  | equal (equivalent : NamedEquivalent first.name second.name)
  /-- The actual original difference has a computed whole-ball-apart presentation. -/
  | distinct (prepared : Division.Prepared (Difference.difference first second))
      (different : ¬ Nonempty (NamedEquivalent first.name second.name))

constructive_injectivity NamedComparison

namespace NamedComparison

/-- Read the checked original-channel comparison from one retained exact difference decision. -/
@[expose] def ofDecision (first second : CoherentNamed)
    (decision : Division.Prepared.Decision (Difference.difference first second)) : NamedComparison first second :=
  match decision with
  | .excluded zero => .equal (Difference.equivalent_of_difference_zero first second zero).symm
  | .prepared prepared => .distinct prepared (fun ⟨equivalent⟩ =>
      Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared
        (Difference.difference_zero_of_equivalent first second equivalent.symm) prepared)

/-- Read the stored comparison agreement using independently proved operational agreement.

The equality branch returns its literal retained certificate. The distinct
branch contradicts the supplied agreement using its own rejection proof;
no selected site or numerical decision is assumed.
-/
def equivalent {first second : CoherentNamed} (comparison : NamedComparison first second)
    (known : NamedEquivalent first.name second.name) : NamedEquivalent first.name second.name :=
  match comparison with
  | .equal actual => actual
  | .distinct _ different => False.elim (different ⟨known⟩)

end NamedComparison

end Purelib.Approximation.Gaussian.Equivalence
