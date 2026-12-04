module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.Comparison
public import Purelib.Approximation.Gaussian.Process.Imaginary.Separation.Rotate
public import Purelib.Approximation.Gaussian.Process.Imaginary.Separation.Sign
import Purelib.Polynomial.Multivariate.Gaussian.Conjugation
import Purelib.Polynomial.Multivariate.Gaussian.Renaming
import Purelib.Data.Fin
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Comparison of real algebraic channels

The original algebraic comparison decides equality or prepares the original
difference. Operational realness of both inputs transports through the actual
difference; a prepared difference then supplies a signed finite inspection of
its rotation.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Multivariate.Gaussian (Normalized)
open Purelib.Approximation.Gaussian.Process.Imaginary (Separation)

/-- The original difference of two operationally real channels is operationally real.

Both original inputs and their actual conjugates remain distinct owners. The
finite coefficient comparison transports the two supplied realness relations
to the original addition-and-negation difference construction.
-/
def differenceReal {first second : CoherentNamed}
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    NamedEquivalent (Difference.difference first second).name
      (Difference.difference first second).conj.name := by
  let bindings : Fin 2 → CoherentNamed := Data.Fin.cases first (fun _ => second)
  let left := Normalized.atom bindings 0
  let right := Normalized.atom bindings 1
  let source := right.add left.neg
  let cached := source.prepareConj
  have same : ∀ index, NamedEquivalent (cached.channels index).name (bindings (id index)).name := by
    intro index
    rewrite [cached.channels_eq index]
    refine Fin.cases ?_ (fun _ => ?_) index
    · exact firstReal.symm
    · exact secondReal.symm
  let conjugated := (source.conj cached).rename bindings id same
  have conjugatedForm : conjugated.form = (source.form.conj).rename id := by
    rewrite [Normalized.rename_form, Normalized.conj_form, cached.after.form_eq]
    rfl
  have forms : source.form.terms = conjugated.form.terms := by
    rewrite [conjugatedForm]
    dsimp only [source, right, left]
    rw [Normalized.add_form, Normalized.neg_form, Normalized.atom_form, Normalized.atom_form]
    decide +kernel
  exact source.compare conjugated forms

namespace Sidecar

/-- The paid rotation observations and separation from one prepared real difference. -/
abbrev RotationEvidence {channel : CoherentNamed}
    (real : NamedEquivalent channel.name channel.conj.name) (prepared : Division.Prepared channel) :=
  let actual := Separation.prepareRotateDifference real prepared
  (observed : Separation.ConjugateObservations channel.rotate actual (Separation.conjugateGap actual ^ 2)) ×
    { result : Separation channel.rotate // result = observed.separation (Separation.conjugateGap_positive actual)
      (Separation.conjugateGap_paid actual) }

/-- The finite signed inspection associated with the same paid rotation observations. -/
abbrev RotationSign {channel : CoherentNamed}
    {real : NamedEquivalent channel.name channel.conj.name} {prepared : Division.Prepared channel}
    (retained : RotationEvidence real prepared) :=
  let separation := retained.2.1
  Sigma fun report : Acquisition.Signed.Requested.Report separation.based
    (Acquisition.State.initial separation.based) separation.gap separation.positive =>
    Acquisition.Signed.Gap.Decision.Outcome separation.based report.retained separation.gap

set_option genInjectivity false in
/-- The same paid rotation observations and their computed finite sign inspection. -/
structure RotationResult {channel : CoherentNamed}
    (real : NamedEquivalent channel.name channel.conj.name) (prepared : Division.Prepared channel) where
  /-- The observations and separation constructed from the original preparation. -/
  retained : RotationEvidence real prepared
  /-- The signed inspection at the same retained separation. -/
  sign : RotationSign (real := real) (prepared := prepared) retained

constructive_injectivity RotationResult

/-- The equality or signed-rotation result indexed by the same original algebraic comparison. -/
abbrev RealOutcome {first second : CoherentNamed} {left : Sidecar first} {right : Sidecar second}
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) (compared : Compared left right) : Type 1 :=
  match compared.decision with
  | .excluded _ => ULift.{1} (NamedEquivalent first.name second.name)
  | .prepared prepared => RotationResult (differenceReal firstReal secondReal) prepared

/-- Compare the original algebraic inputs and retain either equality or the signed original difference.

The compared record retains both supplied sidecars and the actual difference
decision. In the prepared branch the same original difference supplies the
rotation observations, positive rational gap and finite signed acquisition.
-/
def compareReal {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    (compared : Compared left right) × RealOutcome firstReal secondReal compared := by
  let compared := compare left right
  refine ⟨compared, ?_⟩
  unfold RealOutcome
  cases selected : compared.decision with
  | excluded zero =>
      exact ⟨(Difference.equivalent_of_difference_zero first second zero).symm⟩
  | prepared prepared =>
      let retained := Separation.ofPreparedReal (differenceReal firstReal secondReal) prepared
      exact ⟨retained, retained.2.1.decideSign⟩

/-- The real comparison retains the same actual original algebraic comparison. -/
theorem compareReal_compared {first second : CoherentNamed} (left : Sidecar first) (right : Sidecar second)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (secondReal : NamedEquivalent second.name second.conj.name) :
    (compareReal left right firstReal secondReal).1 = compare left right := (rfl)

end Sidecar
end Purelib.Approximation.Gaussian.Provenance.Algebraic

end
