module

public import Purelib.RationalFunctions.Multivariate.SquareRoot
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Function.Iterate
public import Purelib.Approximation.Rational.Request.Square

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained finite Newton requests

The original bounded allowance search and the supplied saved estimate stay
in an exact dependent tuple with the actual computed result. Adoption reads
those original objects directly; construction runs the finite Newton iterator
once after the same retained search has selected its count.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Rational.Geometric

/-- An original finite selection together with the same saved estimate and its actual finite Newton result.

The defining equations retain constructor provenance only. Mathematical
residual and derivative guarantees follow independently from the original
Newton laws and the genuine initial domain/positivity/error certificates.
-/
@[expose] def Request (target initial : RationalFunction 2) (scale epsilon : Rational) : Type :=
  (selection : Search.Selection scale 0 epsilon) ×
    {pair : RationalFunction 2 × RationalFunction 2 //
      pair.1 = initial ∧ pair.2 = refine target selection.stage initial}

namespace Request

variable {target initial : RationalFunction 2} {scale epsilon : Rational}

/-- Read the same original finite bounded-search cache. -/
@[expose] def selection (request : Request target initial scale epsilon) : Search.Selection scale 0 epsilon :=
  request.1

/-- Read the supplied saved estimate without replaying its original construction. -/
@[expose] def first (request : Request target initial scale epsilon) : RationalFunction 2 := request.2.val.1

/-- Read the actual retained finite Newton result without replaying the iterator. -/
@[expose] def last (request : Request target initial scale epsilon) : RationalFunction 2 := request.2.val.2

/-- The request retains the exact original saved estimate. -/
theorem first_original (request : Request target initial scale epsilon) : request.first = initial :=
  request.2.property.1

/-- The retained result belongs to the same original target, selected count and saved estimate. -/
theorem last_original (request : Request target initial scale epsilon) :
    request.last = refine target request.selection.stage initial := request.2.property.2

/-- Adopt the actual supplied selection and both original expression caches through their exact equations. -/
def ofEstimates (selection : Search.Selection scale 0 epsilon)
    (first last : RationalFunction 2) (first_eq : first = initial)
    (last_eq : last = refine target selection.stage initial) : Request target initial scale epsilon :=
  ⟨selection, ⟨(first, last), first_eq, last_eq⟩⟩

/-- The adopter preserves the actual supplied selection and both expression objects literally. -/
theorem ofEstimates_original (selection : Search.Selection scale 0 epsilon)
    (first last : RationalFunction 2) (first_eq : first = initial)
    (last_eq : last = refine target selection.stage initial) :
    (ofEstimates selection first last first_eq last_eq).selection = selection ∧
      (ofEstimates selection first last first_eq last_eq).first = first ∧
      (ofEstimates selection first last first_eq last_eq).last = last := ⟨rfl, rfl, rfl⟩

/-- Compute one retained finite request from the same target and saved original estimate.

The selection and actual finite iterator result are each constructed once.
Later readers use only their stored projections; no derivative, metric or
source program is built by this constructor.
-/
def build (target initial : RationalFunction 2) (scale : Rational) (nonnegative : 0 ≤ scale)
    (epsilon : Rational) (positive : 0 < epsilon) : Request target initial scale epsilon :=
  let selection := Search.Selection.build scale nonnegative 0 epsilon positive
  let last := refine target selection.stage initial
  ofEstimates selection initial last rfl rfl

open Purelib.Data.Function (iterateMap_add)

/-- Continue from the supplied original estimate and its retained scalar error radius.

The original count and both readback equations certify the saved prefix.
The existing request builder computes only the missing tail, using the
same supplied estimate and cached radius as its actual initial operands.
-/
def after (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (_savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) : Request target saved radius requested :=
  build target saved radius
    (Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) radiusOriginal)
      (quarterRadius_nonneg scaleNonnegative count)) requested positive

/-- The continuation retains the exact original request factory and supplied cache operands. -/
theorem after_original (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) :
    after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive =
      build target saved radius
        (Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) radiusOriginal)
          (quarterRadius_nonneg scaleNonnegative count)) requested positive := by
  rfl

/-- The actual continuation keeps its selected cache, saved estimate and original tail expression.

The first field is the supplied saved object itself. The selected search
and its finite Newton result are the original builders' actual caches;
these equations do not replay either computation in a later reader.
-/
theorem after_caches (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) :
    let actual := after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive
    actual.selection = Search.Selection.build radius
        (Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) radiusOriginal)
          (quarterRadius_nonneg scaleNonnegative count)) 0 requested positive ∧
      actual.first = saved ∧ actual.last = refine target actual.selection.stage saved := by
  exact ⟨rfl, rfl, rfl⟩

/-- Appending the actual selected tail gives the same original full finite Newton expression. -/
theorem after_append (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) :
    let actual := after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive
    actual.last = refine target (count + actual.selection.stage) initial := by
  let actual := after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive
  have full := iterateMap_add (step target) count actual.selection.stage initial
  change refine target (count + actual.selection.stage) initial =
    refine target actual.selection.stage (refine target count initial) at full
  exact actual.last_original.trans
    ((congrArg (refine target actual.selection.stage) savedOriginal).trans full.symm)

/-- Every genuinely later tail stage pays the same positive request at the total original count. -/
theorem after_later_paid (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) {later : Nat}
    (order :
      (after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive).selection.stage ≤
        later) : quarterRadius scale (count + later) < requested := by
  let actual := after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive
  have radiusReading := (quarterRadius_add scale count later).trans
    (congrArg (fun value => quarterRadius value later) radiusOriginal.symm)
  exact Eq.mpr (congrArg (fun value : Rational => value < requested) radiusReading)
    (actual.selection.later_accurate order)

/-- The original total count strictly pays the new finite request without changing the saved prefix. -/
theorem after_paid (saved : RationalFunction 2) (count : Nat) (radius : Rational)
    (savedOriginal : saved = refine target count initial)
    (radiusOriginal : radius = quarterRadius scale count) (scaleNonnegative : 0 ≤ scale)
    (requested : Rational) (positive : 0 < requested) :
    let actual := after saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive
    quarterRadius scale (count + actual.selection.stage) < requested :=
  after_later_paid saved count radius savedOriginal radiusOriginal scaleNonnegative requested positive (Nat.le_refl _)

open Purelib.Approximation.Rational.Request

/-- Continue two separately retained Newton estimates at a shared explicit paired-error budget.

The two original prefix estimates, counts and radii remain distinct
operands. Each missing tail is requested once through the original
continuation builder, and the existing paired scalar budget certifies
their actual total-radius payment without any physical-width premise.
-/
def paired {firstTarget firstInitial lastTarget lastInitial : RationalFunction 2}
    {firstScale lastScale : Rational}
    (firstSaved : RationalFunction 2) (firstCount : Nat) (firstRadius : Rational)
    (firstOriginal : firstSaved = refine firstTarget firstCount firstInitial)
    (firstRadiusOriginal : firstRadius = quarterRadius firstScale firstCount)
    (firstNonnegative : 0 ≤ firstScale)
    (lastSaved : RationalFunction 2) (lastCount : Nat) (lastRadius : Rational)
    (lastOriginal : lastSaved = refine lastTarget lastCount lastInitial)
    (lastRadiusOriginal : lastRadius = quarterRadius lastScale lastCount)
    (lastNonnegative : 0 ≤ lastScale)
    (floor weight requested : Rational) (floorPositive : 0 < floor) (weightNonnegative : 0 ≤ weight)
    (positive : 0 < requested) :
    (first : Request firstTarget firstSaved firstRadius (Square.pairTarget floor weight requested)) ×
    {last : Request lastTarget lastSaved lastRadius (Square.pairTarget floor weight requested) //
      ((quarterRadius firstScale (firstCount + first.selection.stage) +
        quarterRadius lastScale (lastCount + last.selection.stage)) / floor) ^ 2 * weight < requested} :=
  let budget := Square.pairTarget floor weight requested
  let budgetPositive := Square.pairTarget_pos floorPositive weightNonnegative positive
  let first := after firstSaved firstCount firstRadius firstOriginal firstRadiusOriginal firstNonnegative
    budget budgetPositive
  let last := after lastSaved lastCount lastRadius lastOriginal lastRadiusOriginal lastNonnegative
    budget budgetPositive
  ⟨first, last, Square.pairTarget_paid floorPositive weightNonnegative positive
    (quarterRadius_nonneg firstNonnegative (firstCount + first.selection.stage))
    (quarterRadius_nonneg lastNonnegative (lastCount + last.selection.stage))
    (after_paid firstSaved firstCount firstRadius firstOriginal firstRadiusOriginal firstNonnegative
      budget budgetPositive).1
    (after_paid lastSaved lastCount lastRadius lastOriginal lastRadiusOriginal lastNonnegative
      budget budgetPositive).1⟩

/-- The paired constructor retains both exact original tail-request caches on every input. -/
theorem paired_original {firstTarget firstInitial lastTarget lastInitial : RationalFunction 2}
    {firstScale lastScale : Rational}
    (firstSaved : RationalFunction 2) (firstCount : Nat) (firstRadius : Rational)
    (firstOriginal : firstSaved = refine firstTarget firstCount firstInitial)
    (firstRadiusOriginal : firstRadius = quarterRadius firstScale firstCount)
    (firstNonnegative : 0 ≤ firstScale)
    (lastSaved : RationalFunction 2) (lastCount : Nat) (lastRadius : Rational)
    (lastOriginal : lastSaved = refine lastTarget lastCount lastInitial)
    (lastRadiusOriginal : lastRadius = quarterRadius lastScale lastCount)
    (lastNonnegative : 0 ≤ lastScale)
    (floor weight requested : Rational) (floorPositive : 0 < floor) (weightNonnegative : 0 ≤ weight)
    (positive : 0 < requested) :
    let actual := paired firstSaved firstCount firstRadius firstOriginal firstRadiusOriginal firstNonnegative
      lastSaved lastCount lastRadius lastOriginal lastRadiusOriginal lastNonnegative
      floor weight requested floorPositive weightNonnegative positive
    actual.1 = after firstSaved firstCount firstRadius firstOriginal firstRadiusOriginal firstNonnegative
        (Square.pairTarget floor weight requested) (Square.pairTarget_pos floorPositive weightNonnegative positive) ∧
      actual.2.1 = after lastSaved lastCount lastRadius lastOriginal lastRadiusOriginal lastNonnegative
        (Square.pairTarget floor weight requested)
          (Square.pairTarget_pos floorPositive weightNonnegative positive) := by
  exact ⟨rfl, rfl⟩

end Request

end Purelib.RationalFunctions.Multivariate.RationalFunction.SquareRoot
