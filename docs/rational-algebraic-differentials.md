# Exact quadratic algebraic differentials

`Y` is an exact formal coordinate satisfying `Y² = P`. It is stored in finite
coefficient records, and a separate denotation binds it to an original selected
root channel. A rational root sample is never substituted for this defining
relation.

## Headline Picard–Lefschetz, Gauss–Manin, and Legendre classification APIs

The public curve facades [Purelib.Curves.Hyperelliptic](../Purelib/Curves/Hyperelliptic.lean)
and [Purelib.Curves.Legendre](../Purelib/Curves/Legendre.lean) expose the
hypothesis-free headline theorems taking only intrinsic family and path data
across arbitrary genus and both degree parities (`2g + 1` and `2g + 2`):

- **Local Picard–Lefschetz monodromy:**
  [`picardLefschetzTheorem`](../Purelib/Curves/Hyperelliptic/PicardLefschetz.lean)
  for any `SimpleNodalHyperellipticFamily` (computed pair box, oriented
  meridians, symplectic basis, vanishing cycle, multiplicity-1 transvection,
  inverse, intersection preservation, orthogonal-handle fixation, and
  nontriviality), and
  [`legendrePicardLefschetzTheorem`](../Purelib/Curves/Legendre/PicardLefschetz.lean)
  for Legendre sites `0` and `1` with winding-2 smoothing and `±1` transverse twists.
- **Gauss–Manin period transport:**
  [`gaussManinTransportTheorem`](../Purelib/Curves/Hyperelliptic/GaussManin/Transport.lean)
  on any `RegularHyperellipticFamily` and `AdmissibleParameterPath` (Stage-1
  `PreparedPath`, endpoint curves, `PairedPeriodBank.ofCurve`,
  `riemann_period_theorem`, symplectic `actBraidWord` homology transport and
  inverse, and dual period rows), plus Legendre
  [`transportPolygonal`](../Purelib/Curves/Legendre/GaussManin/Transport.lean)
  (with dual transpose evaluation) and `transportSafePath` /
  `transportSafePathOfCons` (with composition, reversal, round-trip, chart
  invariance, and standard-loop Picard–Lefschetz agreement).
- **Gauss–Manin connection and transport agreement:**
  [`gaussManinConnectionTheorem`](../Purelib/Curves/Hyperelliptic/GaussManin/Connection.lean)
  (complete `2g × 2g` algebraic connection bank, exact primitives, modulo-exact
  identities, coordinate uniqueness, returning-path primitive cancellation, and
  path-derived `FibreConnection.ofPathStart` / `ofPathFinish`),
  [`legendreConnectionAt`](../Purelib/Curves/Legendre/GaussManin/Connection.lean)
  (cleared rows, frame-free increment-ball ceilings and cleared matrix-vector
  action, and automatic `ConnectionCertificate.ofJet` /
  `PicardFuchsCertificate.ofJet` builders), and unified Stage-5 agreement in
  [`pathAgreement` / `nodalMonodromy_agreement`](../Purelib/Curves/Hyperelliptic/GaussManin/Connection.lean)
  (requiring no endpoint region hypotheses) and
  [`safePathAgreement` / `safePathAgreementOfCons` / `rectangularHomotopy_agreement`](../Purelib/Curves/Legendre/GaussManin/Connection.lean).
- **Legendre based-loop classification and regular connectors:**
  [`BasedLoop`](../Purelib/Curves/Legendre/Classification.lean) at
  `λ* = 1/4 + 2i` with decidable checked polygonal constructor
  `BasedLoop.ofPolygonalChecked`, idempotent terminating normalizer
  `BasedLoop.normalize`, exact signed-image characterization
  `BasedLoop.signedImage_iff` (excluding `-I`), 2-segment regular connectors
  `connectorToBase` from any `λ ∈ ℚ[i] \ {0, 1}`, and direct handoff to
  `PeriodMonodromy` and automatic period positivity.

## Representation and guards

[Expression](../Purelib/Algebra/Quadratic/Pair/Polynomial.lean) stores
`(A + B Y)/C`, where `P`, `A`, `B` and `C` are descending Gaussian-rational
polynomial tables. Its numerator is the original `Pair Coefficients (-P)`:
the pair library uses `j² = -parameter`, so this sign gives `Y² = P`.
For `P = 2`, multiplication reads `(a,b)(c,d) = (ac + 2bd, ad + bc)`.

`Expression.generator`, `scalar`, `add`, `mul`, `neg`, `sub` and `scale`
construct these tables without choosing a root. `generator_square` derives
the exact coefficient certificate for `Y²=P`. `Defined expression point`
requires the original displayed denominator to be nonzero. `evaluate` is a
total scalar computation; its quotient meaning requires that guard.

`Expression.compare left right` caches the two cleared differences.
`Comparison.check` returns an equality certificate, a real-coordinate
obstruction or an imaginary-coordinate obstruction. `Equal.evaluate_eq`
uses both original domain guards. `Equal.symm` reverses the certificate.
A failed check proves failure of this coefficient identity; it does not prove
inequality on a selected sheet. No injectivity of evaluation is assumed.

[Expression.cancel](../Purelib/Algebra/Quadratic/Pair/Polynomial/Reduction.lean)
caches both Euclidean calculations, their reduced expression and the original
denominator factorization. `Cancellation.defined` and `evaluate_eq` transport
an admitted original quotient. A reduced expression can additionally be defined
at a cancelled zero without making the original quotient defined there.

`Expression.prepareInverse expression` caches the norm numerator
`N = A²-PB²` and the inverse `C²(A-BY)/(C N)`. Retaining `C` in the new
denominator preserves the original domain. `Inverse.check point` returns
`admitted`, `undefined` or `normObstructed`, with the actual guard evidence.
The norm route requires both `C(point) ≠ 0` and `N(point) ≠ 0`. For `P=1`
and selected `Y=1`, `1+Y` has value two and norm zero; `normObstructed` only
rejects this inversion route.

## Exact differentiation

[Expression.derivative](../Purelib/Algebra/Quadratic/Pair/Polynomial/Derivative.lean)
computes finite coefficient derivatives and the rule `Y'=P'Y/(2P)`.
Its denominator is `2P C²`. `defined_derivative` derives its guard from the
original quotient guard and `P(point) ≠ 0`.

The public certificates `derivative_add`, `derivative_neg`, `derivative_mul`,
`derivative_scalar`, `derivative_scale` and `derivative_inverse` give the
sum, product and guarded inverse rules. `derivative_generator_relation`
certifies that differentiating `Y²-P` gives zero.

Construct the inverse root with `Expression.inverseRoot P`, meaning `Y/P`.
`inverseRoot_equation` proves `2P Q'+P'Q=0`. For a primitive numerator `R`,
`oddReciprocal P n R` means `R Y/P^(n+1)`, hence `R/Y^(2n+1)` on its
original domain. `oddPrimitiveDerivative` computes the derivative table, and
`derivative_oddReciprocal` certifies it for every `n`. In particular,

```text
(R/Y)'  = (2P R' - R P')/(2Y³)
(R/Y³)' = (2P R' - 3R P')/(2Y⁵).
```

[Parameter calculus](../Purelib/Algebra/Quadratic/Pair/Polynomial/Parameter.lean)
uses the retained nested finite tables `Parameter.Family Canonical`.
`fromFamily` specializes the four source tables; `parameterDerivative`
computes their parameter slopes. `directional_generator` gives the generator
rule for any retained slope. `mixedFamilyDerivative`,
`derivative_parameterDerivative` and `mixedDirectionalDerivative_comm`
provide the spatial/parameter and commuting mixed coefficient laws.
The first, second and mixed inverse-root constructors retain their exact
numerators and the same original radicand. These identities alone do not
certify differentiation of a moving-cycle integration program.

The [finite parameter connection bank](../Purelib/Curves/Hyperelliptic/Differentials/Basis/Parameter/Connection.lean)
prepares the original odd or even basis derivative in each `Fin (2g)` slot.
`ofRegularSpecialization` takes the original bivariate family and the exact
specialization certificates for its degree, leading coefficient and
squarefree condition. The result shares the same fibre, reciprocal jet and
reduction preparation across the bank. `row_eq` and the parity-specific
readbacks identify each literal stored row. `row_coefficient_eq` uses its
computed coordinates and the two exact primitive derivatives, and
[observePrimitives](../Purelib/Curves/Hyperelliptic/Differentials/Basis/Parameter/Connection/Observation.lean)
uses those same retained primitive owners on a supplied path.

## Binding the original sheet

[Expression.Denotation](../Purelib/Algebra/Quadratic/Pair/Polynomial/Gaussian.lean)
retains the source expression, original guard, cached scalar pair and channel,
and `PowerIdentity generator 2 (P.eval point)`. Obtain that power identity
from the original root certificate with `PowerIdentity.ofSquare certificate.square`.
Then call

```text
Expression.retain expression point certificate.value guard identity
```

The channel uses the original `Pair.Gaussian.denote id` interpretation.
[Expression.retainValue](../Purelib/Algebra/Quadratic/Pair/Polynomial/Gaussian/Readback.lean)
accepts an already cached scalar pair and its exact readback certificate.
Neither constructor requires an injective polynomial-evaluation map.
The stronger scalar `Pair.Gaussian.Realization` remains available only under
its actual coefficient-injection and nonsquare hypotheses.

`Denotation.reinterpret source target equal targetDefined` consumes
`target.Equal source.source` and retains the same pair and channel.
`Denotation.scale source factor` evaluates the polynomial factor once and
retains the scaled pair, original source and numerical product comparison.
`Denotation.transport source target equivalent` reuses the pair at an
explicitly compared target generator; `transport_equivalent` derives the
channel comparison. Callers retain the two original owners and their actual
branch comparison, as the production coefficient records do.

`Denotation.reciprocal source attempt admitted` derives norm-factor
preparation and the actual reciprocal comparison from the retained inversion
attempt. For an original inverse-root denotation, `inverseRoot_reciprocal`
compares the actual reciprocal of the same apart generator to its cached
`Y/P` channel. Neither operation selects another root.

## Production constructors

| Owner and constructor | Retained meaning |
| --- | --- |
| [DifferentialResidualBounds.build](../Purelib/Integration/InverseModel/InverseModelDifferentialResidual.lean) | The actual Newton–Schulz model, polynomial residual `J=2Pq'+P'q`, exact error `q-Q`, its cached formal derivative and their coefficient error equation. |
| [OddPowerDifferential.ofCoefficients](../Purelib/Curves/Hyperelliptic/Differentials/OddPower/Basic.lean) / [interpret](../Purelib/Curves/Hyperelliptic/Differentials/OddPower/Evaluation.lean) | The exact numerator, scale and odd power at the original sheet channel. `reciprocal_power_equivalent` (in [OddPower/Evaluation.lean](../Purelib/Curves/Hyperelliptic/Differentials/OddPower/Evaluation.lean)) compares to the actual reciprocal-power program. |
| [SquareFactor.prepare](../Purelib/Curves/Hyperelliptic/Differentials/SquareFactor.lean) and [NamedTransport.interpretation](../Purelib/Integration/Algebraic/SquareFactor/NamedTransport.lean) | The actual decomposition and cancelled weight, its cached `Weight.algebraic`, the original root power identity and reduced denominator guard. `coefficient_transport` and [SourceTransport.source_original](../Purelib/Integration/Algebraic/SquareFactor/SourceTransport.lean) retain the original-coordinate guard. |
| [ReciprocalRootNames.ofOwner / ofPreparedEdge](../Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalRootNames.lean) | The original scaled root, actual chart polynomial and coordinate, cached radicand value, exact inverse coefficients and actual reciprocal. |
| `ScaledRoot.Coefficients.build`, then [ReciprocalRootOwners.Coefficient.build](../Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalRootOwners.lean) | The guarded affine-pullback table, derived finite equality, same cached pair/channel, and transport to the operationally attached owner. |
| [PreparedReciprocalSamples.acquire](../Purelib/Curves/Hyperelliptic/Charts/Reciprocal/PreparedReciprocalSamples.lean) | One original query root, coefficient cache, attached owner and transported channel; `Reading` retains the observation of that same channel and the original error allowance. |

The numerical model retains `e=1-Pq²` and `J`; finite refinement does not
set either residual to zero. Alignment with a selected sheet comes from the
original continued seed and root comparisons, rather than the square residual
alone. The primitive residual/budget constructors derive
quantitative comparisons from these actual stored data. Algebraic derivative
identities and requested numerical derivative bounds remain distinct.

Reciprocal-chart inversion keeps the original source-zero guard, degree shape,
radicand identity and Jacobian `-z²`. At an even-degree chart origin a reduced
expression may be defined while the original affine pullback is undefined.
Branch-point treatment continues through the existing regular local charts
and original-sheet transports; the original curve is not replaced by one
with a globally nonzero radicand.

## Exact primitives, endpoints and paths

[Algebraic.prepare](../Purelib/Integration/Path/Primitive/Algebraic.lean)
retains an original differential `omega` and proposed primitive `F`, caches
`F.derivative`, and compares its two cleared coefficient tables with `omega`.
`Attempt.check` returns `Exact omega F` or an identified coefficient
obstruction. `Exact.derivative_eq` gives the checked formal identity. The
constructor computes the derivative certificate; callers do not supply the
identity it is meant to check.

`Algebraic.Endpoint.retain` binds the original chart primitive to the root at
its actual lifted point, using the original square provenance and denominator
guard. `EndpointBank` retains each endpoint's own radicand, chart, point,
sheet and denotation. `boundary`, `Boundary.telescopes`, `reverse`, `append`
and `closed` operate on signed occurrences in that bank. Endpoint cancellation
does not multiply pairs belonging to different radicands. Literal closure
includes the lifted sheet; `sheetChanging_not_closed` excludes a base loop
whose lift ends on another sheet.

[Endpoint.prepareTransport](../Purelib/Integration/Path/Primitive/Algebraic/Transport.lean)
retains the actual chart map, both original endpoints, its root-scaling
comparison and both computed scalar coefficient differences.
`TransportAttempt.check` checks those differences, and `Transport.equivalent`
derives equality of the original primitive channels. This permits a
cross-chart join without replacing either root owner.

The [numerical adapters](../Purelib/Integration/Path/Primitive/Algebraic/Numerical.lean)
are conditional on admitted finite model data. `Endpoint.sample` or
`sampleScalar` retains an endpoint sampler; `Sampling.edgeTo` consumes
`PrimitiveEdge.PolynomialModels` for the actual edge program. Those models
contain its original cells, local polynomial primitives, derivative residuals,
endpoint comparisons and finite budgets. The adapter derives the integral
comparison rather than taking it as another premise.
[EdgeAdmission.build](../Purelib/Integration/Path/Primitive/Algebraic/Path.lean)
keeps both the exact primitive check and these numerical models;
`Admissions.toPath` and `closed` reuse its stored numerical edges and original
programs. `Endpoint.sidecar` interprets its cached coefficients using an
intrinsic sidecar for the original selected root; its square equation alone
does not supply that admission. `PrimitiveEdge.outputSidecar` transports those
endpoint constructions through the edge's retained comparison.
Two endpoint sidecars can also use `Sidecar.compare` to decide their selected
values. Such a comparison is separate from formal chart transport: agreement
at a selected root does not make unequal coefficient tables equal.
`PrimitivePath.integralSumSidecar` transports admitted endpoint
evidence to the original path sum through its endpoint comparison;
`ClosedPrimitiveBoundary.integralSumSidecar` uses the boundary's own exact
zero comparison. Neither operation identifies distinct endpoint owners.
The generic admission does not itself certify that an arbitrary
program integrates `omega`: that semantic link remains an obligation of its
source models. The Legendre attachment below supplies the link for its
original six certified differential programs.

## Admitted Legendre differential-program relations

The connection and Picard--Fuchs constructors concern one fixed parameter
and one original lifted cycle shared by all six programs. Their first and
second channels integrate the displayed parameter derivatives of the
differentials.

The admitted construction follows the original data through these owners:

1. [Source.Cache.ofPatch](../Purelib/Curves/Legendre/Periods/Jets/Source.lean)
   retains the continued regular patch, original Newton model, the three
   polynomial reductions and their computed residual ceilings. `Cache.request`
   chooses one depth above the supplied floors, computes one actual refined
   model, and retains its shared `q²`, `q³`, `q⁵`, six integrand tables and three
   relation tables. Integrand and endpoint requests are paid before the common
   source model is selected.
2. [Source.CellModels.build](../Purelib/Curves/Legendre/Periods/Jets/Source/Cells.lean)
   restricts those retained tables to the actual segment.
   [Source.Cell.Admission.build](../Purelib/Curves/Legendre/Periods/Jets/Source/Stage.lean)
   consumes its primitive residual bounds, original endpoint plans, actual
   [Vertex.Bank.Found](../Purelib/Curves/Legendre/Periods/Jets/Source/Vertices/Bank.lean)
   entries and common-root branch geometry. Local and bank samples are compared
   through their original root owners and observed error bounds. A sheet label
   alone never establishes root agreement.
3. `Source.Stage.ofAdmissions` retains the computed path budget, finite bank,
   lifted basepoint entry and actual admitted source chain. Its
   `zero_error_le`, `one_error_le` and `scalar_error_le` derive the three
   whole-row bounds. Each stage cancels its own repeated basepoint reading.
   Different refinements may start at different points; no equality between
   their primitive samples is required.
4. [Source.Attachment](../Purelib/Curves/Legendre/Periods/Jets/Source/Attachment.lean)
   requires such a stage at every original refinement, and identifies its
   literal six cell lists with the six original `CertifiedPeriodProgram`
   models. [SynchronizedPeriodJet.ofSource](../Purelib/Curves/Legendre/Periods/Jets/Basic.lean)
   retains those programs, their shared cycle and this attachment.

[`PreparedParents.staged`](../Purelib/Curves/Legendre/Periods/Jets/Source/Path/Covered/Jet.lean)
uses the actual Stage source lists on any retained closed centered chain,
including the empty spine. The same construction supplies all six original
certified programmes and their fixed-cycle jet. `staged_cells` retains the
Stage's exact cell lists; `staged_errorScale` retains the movement scale of
the original physical parents.

The intrinsic coefficient reductions give both connection primitives `R/Y`
and the scalar primitive `R/Y³`. Their numerical derivative discrepancies use
the actual stored `e` and `J`, with bounds derived from clearance, numerator
tables and model refinement. The relation programs use the original ordered
cell tables and inherited arithmetic error scales. A zero allowance for exact
polynomial integration does not assert that the finite inverse-root model is
exact.

From this admitted jet, the high-level calls are simply

```text
ConnectionCertificate.ofJet jet
PicardFuchsCertificate.ofJet jet
```

[ConnectionCertificate](../Purelib/Curves/Legendre/Periods/Jets/Connection.lean)
retains both actual primitive boundaries and both prepared comparisons.
`coordinate_connection` and `connection` derive the original row and vector
`NamedEquivalent` results.
[PicardFuchsCertificate.operational_zero](../Purelib/Curves/Legendre/Periods/Jets/PicardFuchs.lean)
derives equivalence of the original scalar residual with exact zero. Callers
provide the admitted jet, not final `connection_samples_close`,
`residual_samples_close` or integral-equivalence certificates.

The retained [error budget](../Purelib/Integration/Program/Comparison/Budget.lean)
assigns algebraic contribution zero only to the exact coefficient identity.
Quadrature uses the assembled row's geometric error scale; primitive scale
one comes from the actual stage bound. Synchronization uses the actual
prepared left and right carriers' tail-error scales. Their comparison
selections retain the observations and payment proofs used by the result.
Finite `q`, `e` and `J` are not assigned zero numerical error.

## Legendre transport, collars, and punctured-grid periods

The Legendre path-connection layer combines linear [Euler blocks](../Purelib/Calculus/Linear/Euler/Blocks.lean)
with [affine-leg](../Purelib/Curves/Legendre/Paths/AffineLeg.lean),
[axis-segment](../Purelib/Curves/Legendre/Paths/AxisSegment/Connection.lean),
and [safe-path connection](../Purelib/Curves/Legendre/Paths/SafePath/Connection.lean)
owners. Degenerating conic transport and labelled-meridian payments are backed
by the quarter-circuit [inputs](../Purelib/Curves/Legendre/Degeneration/Radial/QuarterCircuit/Inputs.lean),
[regular-crop physical payment](../Purelib/Curves/Legendre/Degeneration/Radial/QuarterPayment/Physical.lean),
and [twist collar](../Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Twist/Collar.lean)
constructions.

On general hyperelliptic curves, punctured-grid period fragments are assembled
from [face entries](../Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/Entries.lean),
[entered paths](../Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/EnteredPaths.lean),
[common meshes](../Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/CommonMeshes.lean),
[face periods](../Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/Periods.lean),
and [fragment route words](../Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Fragment/RouteWords.lean),
with covered Legendre [primitive](../Purelib/Curves/Legendre/Periods/Jets/Source/Path/Covered/Primitive.lean)
and [block](../Purelib/Curves/Legendre/Periods/Jets/Source/Path/Covered/Blocks.lean)
owners supplying retained corner bounds.

## Regression and completion scope

[QuadraticPolynomial](../TestPurelib/Algebra/QuadraticPolynomial.lean) covers both
original sheets at `P=2`, a split norm obstruction, and cancellation at an
original denominator zero. [QuadraticDifferentials](../TestPurelib/Algebra/QuadraticDifferentials.lean)
covers the all-input calculus, an actual continued regular box for `1+x²`,
both original sheets and genuine nonzero finite model residuals.
[OddPower](../TestPurelib/Curves/Hyperelliptic/OddPower.lean) covers powers one, three
and five at the same original generators. [Reciprocal](../TestPurelib/Curves/Hyperelliptic/Reciprocal.lean)
uses actual odd/even chart constructors, both winding sheets, a zero affine
constant term, distinct origin domains and inexact residual transport.
Existing [square-factor transport regressions](../TestPurelib/Integration/Algebraic/SquareFactor/Transport.lean)
retain the original-domain and cancelled-extension distinction.

[AlgebraicPrimitive](../TestPurelib/Integration/AlgebraicPrimitive.lean) exercises
actual multi-edge and cross-chart construction, original endpoint ownership,
numerical adapters and closed-lift versus sheet-changing behavior.
[RegularCycle](../TestPurelib/Curves/Legendre/RegularCycle.lean) builds both original
Legendre sheets, a nonempty four-cell cycle, the shared six-channel source and
admitted stages. Its six polynomial period integrals are zero on this
contractible fixture; it does not demonstrate a nonzero homology period.
[RegularCycleResidual](../TestPurelib/Curves/Legendre/RegularCycleResidual.lean) proves
that the retained early model has nonzero differential residual at the actual
regular-box center `3`, on both sheets. This avoids using a pole outside the
admitted box to demonstrate finite-model inexactness.

[PeriodRelations](../TestPurelib/Curves/Legendre/PeriodRelations.lean) exercises the
two `ofJet` constructors and original operational outputs on both the fixed
and rotating six-program jets. It retains the actual whole-row primitive
programs and checks comparisons with independent starts `2/5` and `3/7`,
including the returned floors and bounds for arbitrary later samples.
[VaryingBasepoint](../TestPurelib/Curves/Legendre/VaryingBasepoint.lean) rotates the
same four admitted cells so later stages start at a distinct retained bank
point. `Rotated.jet` reuses the six original certified programs, their samples
and allowances, with each representative's actual source and endpoint bank.
