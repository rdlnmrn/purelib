module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.Steps.Acquisition.Quarter.Continuation
public import Purelib.Data.Sigma

/-! # Four actual paid quarters on the retained original circuit

An existing first paid quarter is retained unchanged. Three total next
quarter factories use the original circuit's ordered full-cubic seams.
The fourth-to-first seam only derives the closing endpoint comparison;
it does not build the first quarter again. All original quarters, Readings,
actual Owners, operational witnesses and whole factory receipts remain
distinct. The initial supplied Owner is never attached again.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

open Steps.Acquisition.Quarter.Continuation

namespace Steps.Acquisition.Quarter.Circuit

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Meshes
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (finalTarget)
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence (ownerRootName)

variable {site : Fin 2} {parameter : Canonical}
section ActualInputs

variable {circuit : Transport.Circuit site parameter}
variable {firstInput : Input circuit.first}
variable {sourceOwner : OwnerAt site parameter .first (of_decide_eq_true rfl) firstInput.sourceEndpoint}
variable {agreement : InitialAgreement firstInput.sourceEndpoint firstInput.sourceReading sourceOwner}
variable (initial : Input.Realization firstInput sourceOwner agreement)
variable (secondInput : Input circuit.second) (thirdInput : Input circuit.third) (fourthInput : Input circuit.fourth)

attribute [local irreducible] coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] ownerRootName

namespace Execution

namespace Cache

section ClosingType

variable {fourthSourceOwner : OwnerAt site parameter .fourth (of_decide_eq_true rfl) fourthInput.sourceEndpoint}
variable {fourthAgreement : InitialAgreement fourthInput.sourceEndpoint fourthInput.sourceReading fourthSourceOwner}
variable (fourthPaid : Input.Realization fourthInput fourthSourceOwner fourthAgreement)

/-- The exact original closing-receipt carrier retains an abstract actual fourth paid realization.

Its fields remain the original full-cubic seam caches and actual terminal
Owner. Naming this dependent carrier does not construct another seam.
-/
@[expose] def Closing :=
  Transport.Seam.Receipt (left := circuit.fourth) (right := circuit.first)
    fourthPaid.finishReading firstInput.sourceReading fourthPaid.finishOwner fourthPaid.finishEquivalent
    fourthPaid.finish_time firstInput.source_time Waist.directions_join.2.2.2 circuit.fourth_first

/-- The exact original closing-factory equation retains the same actual paid endpoint cache. -/
@[expose] def ClosingFactory
    (retained : Closing (circuit := circuit) (firstInput := firstInput) (fourthInput := fourthInput) fourthPaid) :
    Prop := retained = fourthPaid.seam firstInput Waist.directions_join.2.2.2 circuit.fourth_first

end ClosingType

end Cache

section

attribute [local irreducible]
  Purelib.Riemann.RootContinuation.CoherentRoot.StateCache.Entry.next
  Purelib.Riemann.RootContinuation.CoherentRoot.StateCache.first
  Purelib.Polynomial.Dense.Basic.DensePolynomial.eval

set_option genInjectivity false in
/-- Factory and composition laws for the four paid circuit realizations and closing seam. -/
structure CacheLaws
    (first : Input.Realization firstInput sourceOwner agreement)
    (second : Result.Cache (left := circuit.first) (right := circuit.second)
      (leftInput := firstInput) (sourceOwner := sourceOwner) (agreement := agreement)
      first secondInput Waist.directions_join.1 circuit.first_second)
    (third : Result.Cache (left := circuit.second) (right := circuit.third)
      (leftInput := secondInput) (sourceOwner := second.seam.owner) (agreement := second.seam.nextAgreement)
      second.paid thirdInput Waist.directions_join.2.1 circuit.second_third)
    (fourth : Result.Cache (left := circuit.third) (right := circuit.fourth)
      (leftInput := thirdInput) (sourceOwner := third.seam.owner) (agreement := third.seam.nextAgreement)
      third.paid fourthInput Waist.directions_join.2.2.1 circuit.third_fourth)
    (closing : Cache.Closing
      (circuit := circuit) (firstInput := firstInput) (fourthInput := fourthInput) fourth.paid)
    (returnEquivalent : NamedEquivalent
      (ownerRootName fourth.paid.finishOwner.parameterNonzero fourth.paid.finishOwner)
      (ownerRootName sourceOwner.parameterNonzero sourceOwner)) : Prop where
  /-- The retained first realization is literally the supplied value, without another paid execution. -/
  first_eq : first = initial
  /-- The stored second continuation is the exact original shared continuation factory on its actual inputs. -/
  second_eq : second = Result.Cache.build (left := circuit.first) (right := circuit.second)
    (leftInput := firstInput) (sourceOwner := sourceOwner) (agreement := agreement)
    first secondInput Waist.directions_join.1 circuit.first_second
  /-- The stored third continuation is the exact original shared continuation factory on its actual inputs. -/
  third_eq : third = Result.Cache.build (left := circuit.second) (right := circuit.third)
    (leftInput := secondInput) (sourceOwner := second.seam.owner) (agreement := second.seam.nextAgreement)
    second.paid thirdInput Waist.directions_join.2.1 circuit.second_third
  /-- The stored fourth continuation is the exact original shared continuation factory on its actual inputs. -/
  fourth_eq : fourth = Result.Cache.build (left := circuit.third) (right := circuit.fourth)
    (leftInput := thirdInput) (sourceOwner := third.seam.owner) (agreement := third.seam.nextAgreement)
    third.paid fourthInput Waist.directions_join.2.2.1 circuit.third_fourth
  /-- The closing receipt is exactly the original signed seam factory on these SAME retained endpoints. -/
  closing_eq : Cache.ClosingFactory
    (circuit := circuit) (firstInput := firstInput) (fourthInput := fourthInput) fourth.paid closing
  /-- The final comparison composes the SAME original closing witness and original initial source agreement. -/
  returnEquivalent_eq : returnEquivalent = closing.joined.trans agreement

set_option genInjectivity false in
/-- Four actual paid realizations retain the same original ordered continuation and closing factories.

Each Input retains its whole original Steps quarter or actual numerical
Layer. The first paid realization is supplied unchanged. Three actual
continuations pass the literal stored finish Owner and operational witness
forward; the last original signed seam derives closure without rebuilding
the first quarter. No desired return relation is an input.
-/
structure Cache where
  /-- The SAME supplied complete first paid realization. -/
  first : Input.Realization firstInput sourceOwner agreement
  /-- The complete actual first-to-second continuation on the SAME initial Owner and witness. -/
  second : Result.Cache (left := circuit.first) (right := circuit.second)
    (leftInput := firstInput) (sourceOwner := sourceOwner) (agreement := agreement)
    first secondInput Waist.directions_join.1 circuit.first_second
  /-- The complete actual second-to-third continuation on the SAME preceding stored Owner and witness. -/
  third : Result.Cache (left := circuit.second) (right := circuit.third)
    (leftInput := secondInput) (sourceOwner := second.seam.owner) (agreement := second.seam.nextAgreement)
    second.paid thirdInput Waist.directions_join.2.1 circuit.second_third
  /-- The complete actual third-to-fourth continuation on the SAME preceding stored Owner and witness. -/
  fourth : Result.Cache (left := circuit.third) (right := circuit.fourth)
    (leftInput := thirdInput) (sourceOwner := third.seam.owner) (agreement := third.seam.nextAgreement)
    third.paid fourthInput Waist.directions_join.2.2.1 circuit.third_fourth
  /-- The original signed fourth-to-first handoff on the SAME actual paid terminal Owner. -/
  closing : Cache.Closing
    (circuit := circuit) (firstInput := firstInput) (fourthInput := fourthInput) fourth.paid
  /-- The derived actual terminal-to-initial full-cubic comparison. -/
  returnEquivalent : NamedEquivalent
    (ownerRootName fourth.paid.finishOwner.parameterNonzero fourth.paid.finishOwner)
    (ownerRootName sourceOwner.parameterNonzero sourceOwner)
  /-- Factory and composition laws for the retained quarters and closing seam. -/
  laws : CacheLaws initial secondInput thirdInput fourthInput first second third fourth closing returnEquivalent

end

namespace Cache

/-- Retain the identical first paid realization and execute the same ordered next-quarter/seam factories once. -/
def build : Cache initial secondInput thirdInput fourthInput :=
  let second := Result.Cache.build (left := circuit.first) (right := circuit.second)
    (leftInput := firstInput) (sourceOwner := sourceOwner) (agreement := agreement)
    initial secondInput Waist.directions_join.1 circuit.first_second
  let third := Result.Cache.build (left := circuit.second) (right := circuit.third)
    (leftInput := secondInput) (sourceOwner := second.seam.owner) (agreement := second.seam.nextAgreement)
    second.paid thirdInput Waist.directions_join.2.1 circuit.second_third
  let fourth := Result.Cache.build (left := circuit.third) (right := circuit.fourth)
    (leftInput := thirdInput) (sourceOwner := third.seam.owner) (agreement := third.seam.nextAgreement)
    third.paid fourthInput Waist.directions_join.2.2.1 circuit.third_fourth
  let closing := fourth.paid.seam firstInput Waist.directions_join.2.2.2 circuit.fourth_first
  let returned := closing.joined.trans agreement
  ⟨initial, second, third, fourth, closing, returned, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

section LawProjections

variable {initial secondInput thirdInput fourthInput}
variable (cache : Cache initial secondInput thirdInput fourthInput)

/-- The retained first realization is literally the supplied value, without another paid execution. -/
theorem first_eq : cache.first = initial := cache.laws.first_eq

/-- The stored second continuation is the exact original shared continuation factory on its actual inputs. -/
theorem second_eq : cache.second = Result.Cache.build (left := circuit.first) (right := circuit.second)
    (leftInput := firstInput) (sourceOwner := sourceOwner) (agreement := agreement)
    cache.first secondInput Waist.directions_join.1 circuit.first_second :=
  cache.laws.second_eq

/-- The stored third continuation is the exact original shared continuation factory on its actual inputs. -/
theorem third_eq : cache.third = Result.Cache.build (left := circuit.second) (right := circuit.third)
    (leftInput := secondInput) (sourceOwner := cache.second.seam.owner)
    (agreement := cache.second.seam.nextAgreement)
    cache.second.paid thirdInput Waist.directions_join.2.1 circuit.second_third :=
  cache.laws.third_eq

/-- The stored fourth continuation is the exact original shared continuation factory on its actual inputs. -/
theorem fourth_eq : cache.fourth = Result.Cache.build (left := circuit.third) (right := circuit.fourth)
    (leftInput := thirdInput) (sourceOwner := cache.third.seam.owner)
    (agreement := cache.third.seam.nextAgreement)
    cache.third.paid fourthInput Waist.directions_join.2.2.1 circuit.third_fourth :=
  cache.laws.fourth_eq

/-- The closing receipt is exactly the original signed seam factory on these SAME retained endpoints. -/
theorem closing_eq : Cache.ClosingFactory
    (circuit := circuit) (firstInput := firstInput) (fourthInput := fourthInput) cache.fourth.paid cache.closing :=
  cache.laws.closing_eq

/-- The final comparison composes the SAME original closing witness and original initial source agreement. -/
theorem returnEquivalent_eq : cache.returnEquivalent = cache.closing.joined.trans agreement :=
  cache.laws.returnEquivalent_eq

end LawProjections

variable (cache : Cache initial secondInput thirdInput fourthInput)

/-- Read the literal actual terminal full-cubic Owner of the fourth paid realization. -/
@[expose] def finishOwner : OwnerAt site parameter .fourth (of_decide_eq_true rfl)
    cache.fourth.paid.finishEndpoint :=
  Result.Cache.finishOwner (left := circuit.third) (right := circuit.fourth)
    (leftInput := thirdInput) (sourceOwner := cache.third.seam.owner) (agreement := cache.third.seam.nextAgreement)
    (previous := cache.third.paid) (nextInput := fourthInput)
    (directions := Waist.directions_join.2.2.1) (stored := circuit.third_fourth) cache.fourth

/-- Read that SAME complete actual returned Owner at the original first source point. -/
@[expose] def returnOwner : OwnerAt site parameter .first (of_decide_eq_true rfl) firstInput.sourceEndpoint :=
  cache.closing.owner

/-- The returned Owner retains the whole actual terminal Owner with only the proved geometric index changed. -/
theorem returnOwner_heq : HEq cache.returnOwner cache.finishOwner := cache.closing.owner_heq

/-- Exact geometric Owner-name transport retains the SAME derived full-cubic return comparison schedule. -/
def returnEquivalentAt : NamedEquivalent
    (ownerRootName cache.returnOwner.parameterNonzero cache.returnOwner)
    (ownerRootName sourceOwner.parameterNonzero sourceOwner) :=
  NamedEquivalent.transport cache.closing.name_eq.symm rfl cache.returnEquivalent

end Cache

end Execution

end ActualInputs

variable {circuit : Transport.Circuit site parameter}
variable {firstReading : ReadingAt circuit.first.actual UniformPrimitiveMesh.firstEndpoint}
variable {firstOriginalOwner : OwnerAt site parameter .first (of_decide_eq_true rfl) UniformPrimitiveMesh.firstEndpoint}
variable {firstOriginal : Steps.Quarter circuit.first.actual circuit.first.regular
  UniformPrimitiveMesh.firstEndpoint firstReading firstOriginalOwner}
variable {sourceOwner : OwnerAt site parameter .first (of_decide_eq_true rfl) UniformPrimitiveMesh.firstEndpoint}
variable {agreement : InitialAgreement UniformPrimitiveMesh.firstEndpoint firstReading sourceOwner}
variable (initial : Quarter firstOriginal sourceOwner agreement)
variable {secondReading : ReadingAt circuit.second.actual UniformPrimitiveMesh.firstEndpoint}
variable {secondOriginalOwner : OwnerAt site parameter .second (of_decide_eq_true rfl)
  UniformPrimitiveMesh.firstEndpoint}
variable (secondOriginal : Steps.Quarter circuit.second.actual circuit.second.regular
  UniformPrimitiveMesh.firstEndpoint secondReading secondOriginalOwner)
variable {thirdReading : ReadingAt circuit.third.actual UniformPrimitiveMesh.firstEndpoint}
variable {thirdOriginalOwner : OwnerAt site parameter .third (of_decide_eq_true rfl) UniformPrimitiveMesh.firstEndpoint}
variable (thirdOriginal : Steps.Quarter circuit.third.actual circuit.third.regular
  UniformPrimitiveMesh.firstEndpoint thirdReading thirdOriginalOwner)
variable {fourthReading : ReadingAt circuit.fourth.actual UniformPrimitiveMesh.firstEndpoint}
variable {fourthOriginalOwner : OwnerAt site parameter .fourth (of_decide_eq_true rfl)
  UniformPrimitiveMesh.firstEndpoint}
variable (fourthOriginal : Steps.Quarter circuit.fourth.actual circuit.fourth.regular
  UniformPrimitiveMesh.firstEndpoint fourthReading fourthOriginalOwner)

attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence.ownerRootName

/-- The old four-Steps-quarter entry specializes the SAME original six-cache execution to its exact inputs.

Each retained paid quarter remains literally the old Quarter type. The
shared implementation selects the same old factories for these Inputs;
all old public cache projections and count specializations remain valid.
-/
@[expose] def Execution :=
  Execution.Cache (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) initial
    (Input.ofSteps secondOriginal rfl) (Input.ofSteps thirdOriginal rfl) (Input.ofSteps fourthOriginal rfl)

namespace Execution

/-- Retain the existing first paid quarter and construct the remaining three in their exact circuit order. -/
def build : Execution initial secondOriginal thirdOriginal fourthOriginal :=
  Cache.build (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) initial
    (Input.ofSteps secondOriginal rfl) (Input.ofSteps thirdOriginal rfl) (Input.ofSteps fourthOriginal rfl)

/-- The old entry is exactly the shared original execution on the SAME four whole original Steps inputs. -/
theorem build_eq : build initial secondOriginal thirdOriginal fourthOriginal =
    Cache.build (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
      (sourceOwner := sourceOwner) (agreement := agreement) initial
      (Input.ofSteps secondOriginal rfl) (Input.ofSteps thirdOriginal rfl) (Input.ofSteps fourthOriginal rfl) := by
  unfold build
  rfl

variable (execution : Execution initial secondOriginal thirdOriginal fourthOriginal)

/-- Read the identical already completed first paid quarter without calling its factory again. -/
@[expose] def first : Quarter firstOriginal sourceOwner agreement := Cache.first execution

/-- The first whole paid execution is literally the supplied cache. -/
theorem first_eq : execution.first = initial := Cache.first_eq execution

/-- Read the complete stored first-to-second handoff and second paid quarter, preserving all input caches. -/
@[expose] def second : Continuation.Result (left := circuit.first) (right := circuit.second)
    execution.first rfl secondOriginal rfl Waist.directions_join.1 circuit.first_second := Cache.second execution

/-- Read the stored second-to-third handoff and third paid quarter on the identical actual second finishOwner. -/
@[expose] def third : Continuation.Result (left := circuit.second) (right := circuit.third)
    execution.second.paid rfl thirdOriginal rfl Waist.directions_join.2.1 circuit.second_third :=
  Cache.third (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) (initial := initial)
    (secondInput := Input.ofSteps secondOriginal rfl) (thirdInput := Input.ofSteps thirdOriginal rfl)
    (fourthInput := Input.ofSteps fourthOriginal rfl) execution

/-- Read the stored third-to-fourth handoff and fourth paid quarter on the identical actual third finishOwner. -/
@[expose] def fourth : Continuation.Result (left := circuit.third) (right := circuit.fourth)
    execution.third.paid rfl fourthOriginal rfl Waist.directions_join.2.2.1 circuit.third_fourth :=
  Cache.fourth (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) (initial := initial)
    (secondInput := Input.ofSteps secondOriginal rfl) (thirdInput := Input.ofSteps thirdOriginal rfl)
    (fourthInput := Input.ofSteps fourthOriginal rfl) execution

/-- Read the complete fourth-to-first full-cubic endpoint comparison without executing the first quarter again. -/
@[expose] def closing : Seam.Receipt (left := circuit.fourth) (right := circuit.first)
    execution.fourth.paid rfl firstReading rfl Waist.directions_join.2.2.2 circuit.fourth_first :=
  Cache.closing (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) (initial := initial)
    (secondInput := Input.ofSteps secondOriginal rfl) (thirdInput := Input.ofSteps thirdOriginal rfl)
    (fourthInput := Input.ofSteps fourthOriginal rfl) execution

/-- Read the literal actual final Owner of the same retained fourth paid quarter. -/
@[expose] def finishOwner : OwnerAt site parameter .fourth (of_decide_eq_true rfl)
    (finalTarget UniformPrimitiveMesh.firstEndpoint execution.fourth.paid.originalQuarter.cache.val) :=
  execution.fourth.paid.finishOwner

/-- Read the same actual final Owner at the first original source's physical index. -/
@[expose] def returnOwner : OwnerAt site parameter .first (of_decide_eq_true rfl)
    UniformPrimitiveMesh.firstEndpoint := execution.closing.owner

/-- The returned physical Owner retains the same whole actual final Owner, track and clearance data. -/
theorem returnOwner_heq : HEq execution.returnOwner execution.finishOwner := execution.closing.owner_heq

/-- Read the retained derived full-cubic return comparison between the actual final and original initial Owners. -/
@[expose] def returnEquivalent : NamedEquivalent
    (ownerRootName execution.finishOwner.parameterNonzero execution.finishOwner)
    (ownerRootName sourceOwner.parameterNonzero sourceOwner) :=
  Cache.returnEquivalent (circuit := circuit) (firstInput := Input.ofSteps firstOriginal rfl)
    (sourceOwner := sourceOwner) (agreement := agreement) (initial := initial)
    (secondInput := Input.ofSteps secondOriginal rfl) (thirdInput := Input.ofSteps thirdOriginal rfl)
    (fourthInput := Input.ofSteps fourthOriginal rfl) execution

/-- The second whole paid quarter and seam are the exact stored factory on the unchanged actual first quarter. -/
theorem second_eq : execution.second = Continuation.Result.build (left := circuit.first) (right := circuit.second)
    execution.first rfl secondOriginal rfl Waist.directions_join.1 circuit.first_second :=
  (Cache.second_eq execution).trans
    (Continuation.Result.build_eq (left := circuit.first) (right := circuit.second)
      execution.first rfl secondOriginal rfl Waist.directions_join.1 circuit.first_second).symm

/-- The third whole paid quarter and seam are the exact stored factory on the unchanged actual second quarter. -/
theorem third_eq : execution.third = Continuation.Result.build (left := circuit.second) (right := circuit.third)
    execution.second.paid rfl thirdOriginal rfl Waist.directions_join.2.1 circuit.second_third :=
  (Cache.third_eq execution).trans
    (Continuation.Result.build_eq (left := circuit.second) (right := circuit.third)
      execution.second.paid rfl thirdOriginal rfl Waist.directions_join.2.1 circuit.second_third).symm

/-- The fourth whole paid quarter and seam are the exact stored factory on the unchanged actual third quarter. -/
theorem fourth_eq : execution.fourth = Continuation.Result.build (left := circuit.third) (right := circuit.fourth)
    execution.third.paid rfl fourthOriginal rfl Waist.directions_join.2.2.1 circuit.third_fourth :=
  (Cache.fourth_eq execution).trans
    (Continuation.Result.build_eq (left := circuit.third) (right := circuit.fourth)
      execution.third.paid rfl fourthOriginal rfl Waist.directions_join.2.2.1 circuit.third_fourth).symm

/-- The closing receipt is the exact original fourth-to-first seam on the SAME stored actual final quarter. -/
theorem closing_eq : execution.closing = Seam.Receipt.build (left := circuit.fourth) (right := circuit.first)
    execution.fourth.paid rfl firstReading rfl Waist.directions_join.2.2.2 circuit.fourth_first :=
  (Cache.closing_eq execution).trans
    (Continuation.seamFactory_eq (left := circuit.fourth) (right := circuit.first)
      execution.fourth.paid rfl firstOriginal rfl Waist.directions_join.2.2.2 circuit.fourth_first)

/-- The retained return witness is derived from the stored closing endpoint and exact original initial agreement. -/
theorem returnEquivalent_eq : execution.returnEquivalent = execution.closing.joined.trans agreement :=
  Cache.returnEquivalent_eq execution

/-- Exact physical endpoint transport preserves the same derived final-to-initial full-cubic return relation. -/
def returnEquivalentAt : NamedEquivalent
    (ownerRootName execution.returnOwner.parameterNonzero execution.returnOwner)
    (ownerRootName sourceOwner.parameterNonzero sourceOwner) :=
  NamedEquivalent.transport execution.closing.name_eq.symm rfl execution.returnEquivalent

/-- The four retained actual paid quarters contain exactly five hundred twelve paid blocks in geometric order. -/
theorem block_count : execution.first.receipt.blockCount + execution.second.paid.receipt.blockCount +
    execution.third.paid.receipt.blockCount + execution.fourth.paid.receipt.blockCount = 512 := by
  rewrite [execution.first.block_count, execution.second.paid.block_count,
    execution.third.paid.block_count, execution.fourth.paid.block_count]
  rfl

/-- The four unchanged original Reading sequences retain five hundred sixteen source and target caches in total. -/
theorem query_count : execution.first.receipt.nodes.length + execution.second.paid.receipt.nodes.length +
    execution.third.paid.receipt.nodes.length + execution.fourth.paid.receipt.nodes.length = 516 := by
  rewrite [execution.first.query_count, execution.second.paid.query_count,
    execution.third.paid.query_count, execution.fourth.paid.query_count]
  rfl

end Execution

end Steps.Acquisition.Quarter.Circuit

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
