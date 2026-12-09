module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Endpoint.Pair
public import Purelib.Curves.Legendre.Periods.Jets.Source.Observations

/-! # Six original spatial cells with both prepared endpoint attachments

The original patch, six uniform requests and two endpoint plans are
retained inputs. Their common model is selected once, then one coordinate
cache constructs the six physical polynomial cells. The original Cell,
both endpoint attachments and the existing six-channel Query consume those
identical selected source and model caches.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Riemann.Normalization.ContinuedInverseRoot.ContinuedNeighborhood (UniformBounds)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedCell)

variable {parameter : Canonical} {count floor firstFloor lastFloor : Nat}
variable {patch : ContinuedNeighborhood (Paths.polynomial parameter) count} {cache : Cache patch}
variable {bounds : UniformBounds patch} {start finish : LiftedPoint 2} {lifted : LiftedCell start finish}
variable {firstSample : ContinuedNeighborhood.Point patch start.coordinate}
variable {lastSample : ContinuedNeighborhood.Point patch finish.coordinate}
variable {allowance firstAllocation lastAllocation target : Rational}

set_option genInjectivity false in
/-- One actual source selection, six physical cell models, the original Cell and its paid six-channel query.

Both endpoint plans are attached to the same retained model stage. The
Cell's complete factory equation binds its exact original lifted segment,
request, models and endpoint containments; the Query keeps that same Cell.
-/
structure Preparation (requests : IntegrandRequests bounds floor (allowance / 4))
    (firstPlan : EndpointPlan firstSample firstFloor firstAllocation)
    (lastPlan : EndpointPlan lastSample lastFloor lastAllocation)
    (startInside : patch.box.Contains start.coordinate) (finishInside : patch.box.Contains finish.coordinate)
    (target : Rational) (positive : 0 < target) where
  /-- Both actual endpoint attachments and their single retained original source request. -/
  attached : EndpointPlan.AttachedPair requests cache firstPlan lastPlan target positive
  /-- The retained coordinate and six polynomial pullbacks of that selected original model. -/
  models : CellModels attached.source start.coordinate finish.coordinate allowance
  /-- The original spatial source Cell built from the selected source and six-model cache. -/
  cell : Cell (parameter := parameter) lifted
  /-- The original Cell retains the complete selected source, six-model cache and physical endpoint admission. -/
  cell_eq : cell = Cell.ofModels attached.source lifted models startInside finishInside
  /-- The existing six-channel query tied to this identical complete original Cell. -/
  query : Query cell

variable (lifted)

/-- Select and cache one physical six-channel source with both original prepared endpoint plans.

The six integrand and two endpoint stage floors are paid internally by the
existing source request. Every polynomial cache is built once after that
selection; neither endpoint root observation is used as another's witness.
-/
def prepare
    (requests : IntegrandRequests bounds floor (allowance / 4)) (cache : Cache patch)
    (firstPlan : EndpointPlan firstSample firstFloor firstAllocation)
    (lastPlan : EndpointPlan lastSample lastFloor lastAllocation)
    (startInside : patch.box.Contains start.coordinate) (finishInside : patch.box.Contains finish.coordinate)
    (allowancePositive : 0 < allowance) (target : Rational) (positive : 0 < target) :
    Preparation (cache := cache) (lifted := lifted)
      requests firstPlan lastPlan startInside finishInside target positive :=
  let attached := EndpointPlan.attachPair requests cache firstPlan lastPlan target positive
  let models := CellModels.build attached.source start.coordinate finish.coordinate allowance allowancePositive.le
  let cell := Cell.ofModels attached.source lifted models startInside finishInside
  let query := Query.ofModels attached.source models startInside finishInside requests allowancePositive
    attached.integrands_paid cell rfl
  ⟨attached, models, cell, rfl, query⟩

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
