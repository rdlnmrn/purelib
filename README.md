# Finite constructive mathematics in Lean

This repository develops mathematics from finite, rational, displayed,
executable data.

Its aim is to push the boundaries of what we can prove entirely rationally
and entirely constructively.

The mathematical policy excludes `classical`, `noncomputable`, choice,
completed infinite carriers, compactness, and infinite series. It also
excludes the three standard axioms `propext`, `Quot.sound`, and
`Classical.choice`. Our tooling checks proofs and constructions against the
project's finite-construction rules. We patch parts of Lean's `Core` library
to supply constructions and proofs that follow those rules.

One goal of ours is to give a rational exposition of theories whose statements
and proofs normally hinge on objects we regard as metamathematically unworkable.
We eschew infinite sets, completed real numbers, quotient types, and σ-algebras.
We want to find other ways to express and prove results about those same
phenomena using finite, rational data.

We prefer to work algebraically. When a calculation calls for approximation,
we give a procedure that returns a rational answer to any requested accuracy
together with a proof of its error bound. Complex continued logarithms (CCLs)
are one way to represent quantities in this form. They let us compute with
those quantities and prove that answers at different precisions agree within
their stated bounds.

An irreducible polynomial over the rationals of degree greater than one has
no rational root. For any positive rational tolerance, we can refine a root
box until the squared norm of the polynomial residual is below that tolerance
at every point in the box. The certified response to each request _is_ the
result.

This work began with a finite, purely rational statement and proof of the
Fundamental Theorem of Algebra and has since grown wildly in many directions.
We now have results in finite measure theory, game theory and linear
programming, spectral and symplectic index theory, algebraic geometry,
rational trigonometry, monodromy, and knot theory. We also formalise work by
others who share the same mathematical outlook.

We check the compiled proofs independently with `con-leche` and `con-ron` to
guard against possible Lean bugs. We wouldn't want to be wrong. The size and
complexity of the Lean codebase and its tooling make the library as much an
engineering project as a mathematical one.

## Where to start

These two PDF expositions are good starting points.

- [RFAP-1](papers/RFAP/RFAP.pdf) presents a finite constructive Fundamental
  Theorem of Algebra and a rational-function argument principle over displayed
  Gaussian-rational polynomials.
- [Sterling arithmetic](papers/Sterling/SterlingArithmetic.pdf) shows how to
  construct and calculate with `e + pi + sqrt(2)`. Its companion sketches the
  finite objects, recognition procedures, and equality conventions more
  formally. [Definitions](papers/Sterling/Definitions.pdf)

## Why this work exists

- Constructive existence proofs give witnesses and algorithms for finding them.
- A proof that avoids assuming an axiom establishes the result from fewer
  assumptions.
- We want to be able to write down every intermediate value in full, at least
  in principle. Our computers are amazing tools for calculation. We should
  orient our mathematics towards what they can compute without inserting
  uncomputable steps “because that's how mathematics works”.

### For applied mathematics

One additional aim is to develop the arithmetic and analysis needed for applied
mathematics without requiring a belief in completed real or complex numbers.
We want to retain the calculations, refinements, algebraic laws, integrals,
roots, and quantitative estimates that make real-number arithmetic useful.
We want to develop this arithmetic without assuming completed infinite sets,
without inheriting the resulting distinction between computable and
noncomputable “real numbers”, and without relying on existence claims that
supply no construction. Every calculation we carry out is finite, and our
mathematics should reflect that.

Consider the familiar law `exp(x) * exp(y) = exp(x + y)`. An engineer needs to
know when this replacement is justified in a calculation and how accurately
to evaluate it. Given suitable input data and any positive rational error
tolerance, our procedure computes finite approximations to both expressions
with a proved bound on their discrepancy. When inputs themselves carry
measurement uncertainty, the calculation must account for their enclosures
as well as the error from approximation.

The goal remains to develop exact rational theories. Rigorous approximation
bounds let us use those theories in calculations that call for numerical
answers.

## License

The project's original code, including the Lean formalisations and scripts,
is licensed under [Zero-Clause BSD (0BSD)](LICENSE-CODE.md).
The project's original TeX manuscripts and compiled papers are licensed under
[Creative Commons Attribution-ShareAlike 4.0 International](LICENSE-PAPERS.md).
Third-party material retains its existing license and copyright notices.

## Theorems and Lean sources

Engineering and mathematical guides are collected in the
[documentation index](docs/README.md).

### Example theorems

These are Lean signatures from the source. A `def` in this list constructs
mathematical data and the certificates promised by its result type.

#### A finite Fundamental Theorem of Algebra

For a positive-degree squarefree polynomial over the Gaussian rationals,
the construction gives an exact root in degree one and as many separated,
refinable rational box tracks as the degree in higher degrees.
[Lean source](papers/RFAP/Chapters/Paper.lean#L352)

```lean
def isolateByBoxes
    {p : GaussianPolynomial} (input : BoxInput p) : BoxResult p
```

#### The exponential addition law for CCLs

For any two coherent inputs, the law certifies that the procedures for
`exp(x) * exp(y)` and `exp(x + y)` agree to any requested rational accuracy.
Both procedures can return successively longer CCL prefixes.
[Lean source](Purelib/Approximation/Gaussian/Exponential/Law.lean#L50)

```lean
@[expose] def exponential_addition (left right : CoherentNamed) :
    BitLaw
      (CoherentNamed.mul
        (Progressive.Range.Coherent.exp left.name)
        (Progressive.Range.Coherent.exp right.name))
      (Progressive.Range.Coherent.exp
        (CoherentNamed.add left right).name)
```

#### Quantitative transcendence of π

Given a nonzero integer polynomial, the construction certifies that its value
on the polygonal approximation procedure for π is separated from zero by a
positive rational bound. `Division.Prepared` retains the evidence needed to
divide by that value.
[Lean source](Purelib/NumberTheory/Transcendence/LindemannPi.lean#L1384)

```lean
def prepared_poly_pi_polygon (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) Polygon.named)
```

#### Period three implies every period

Given a rational polynomial and a rational three-cycle, the construction
returns a refinable bracket for each positive period `n`. The bracket
certifies a sign change of `P^[n](X) - X` and excludes rational points fixed
by a smaller positive iterate.
[Lean source](Purelib/Dynamics/Rational/PeriodThree.lean#L552)

```lean
def orbitOfThreeCycle {P : CoordinatePolynomial} (x0 x1 x2 : Rational)
    (h01 : x0 ≠ x1)
    (hf0 : P.eval x0 = x1) (hf1 : P.eval x1 = x2) (hf2 : P.eval x2 = x0)
    (n : Nat) (hn : 0 < n) : RatPeriodicBracket P n
```

#### Poncelet's general pencil porism

Fix the sequence of oriented conics that the polygon's sides must touch.
If the inscribed walk closes from one starting state, it closes from every
starting state on the same conic. The theorem uses an explicit field of
characteristic other than two and a certified smooth pencil.
[Lean source](Purelib/Geometry/Poncelet/Pencil.lean#L3754)

```lean
variable {K : Type*} [ExplicitField K]

theorem poncelet_general_pencil_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} {hSm : PencilSmooth C D}
    (steps : List (OrientedPencilConic C D hSm)) (s₁ s₂ : PencilState C D) :
    (pencilWalk hTwo steps s₁).Eq s₁ ↔ (pencilWalk hTwo steps s₂).Eq s₂
```

#### Riemann's period theorem for superelliptic curves

Given any squarefree superelliptic curve `y^m = f(x)` (`m ≥ 2`, `deg(f) ≥ 1`,
arbitrary `gcd(m, deg(f))`, specializing to hyperelliptic curves at `m = 2`),
the construction computes the holomorphic differential basis of dimension equal
to the Riemann–Hurwitz genus and procedures for its `A`, `B`, and normalised
period matrices `Ω = A⁻¹ B`. It certifies `A Bᵀ = B Aᵀ`, symmetry `Ω = Ωᵀ`,
and a strictly positive rational lower bound for the imaginary quadratic form
at every nonzero rational vector.
[Lean source](Purelib/Curves/Superelliptic/Periods.lean#L268)

```lean
@[nospecialize] public def Curve.preparePeriods {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : SuperellipticPeriods curve
```

#### Picard–Lefschetz monodromy in arbitrary genus

For a simple nodal hyperelliptic family, the construction finds the vanishing
cycle and proves that transport around the node acts on homology by the
Picard–Lefschetz transvection. It also certifies the inverse action.
[Lean source](Purelib/Curves/Hyperelliptic/PicardLefschetz.lean#L185)

```lean
def picardLefschetzTheorem (family : SimpleNodalHyperellipticFamily) :
    PicardLefschetzResult family
```

#### Reidemeister invariance of the Jones polynomial

Any finite sequence of Reidemeister moves between planar link diagrams
preserves their Jones polynomial.
[Lean source](Purelib/Topology/Knot/Invariants/Jones.lean#L168)

```lean
theorem jones_equivalent {D₁ D₂ : LinkDiagram} (equiv : Equivalent D₁ D₂) :
    jones D₁ = jones D₂
```

#### The matrix Laurent–Toeplitz index theorem

For a matrix Laurent symbol with certified unit-circle clearance, the boundary
index is the negative of the independently computed winding of its determinant
around the unit circle.
[Lean source](Purelib/Polynomial/Laurent/Matrix/Toeplitz.lean#L271)

```lean
theorem index_eq_neg_winding_det {n : Nat} {F : MatrixLaurent n} (comp : MatrixComparison F) :
    comp.index = -comp.detWinding
```

#### Discrete Morse–Maslov index theorem

For any regular finite Dirichlet Jacobi operator with rational diagonal and
nonzero off-diagonal couplings, the symplectic Maslov index of its spatial
transfer path equals its negative inertia—computed purely from rational
Sturm–Liouville transfers and diagonalization, without ODEs, eigenvalues, or
square roots. The same atlas count agrees with the open Souriau Maslov index.
[Lean source](Purelib/LinearAlgebra/SpectralFlow/Maslov/Algebraic/SturmLiouville.lean#L582)

```lean
theorem discrete_morse_maslov_eq_negative_inertia {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0)
    (reg : Matrix.Determinant.Laplace.scalarDeterminant n (jacobiMatrix b c) ≠ 0) :
    sturmLiouvilleMaslovTotal b c hc =
      ((Diagonalization.build (jacobiMatrix b c) (jacobiMatrix_hermitian b c)).signCounts.negative : Int)
```

#### Exact rational Nash equilibria

Given any nonempty two-player game with rational payoff matrices, the
Lemke–Howson complementary pivoting construction returns exact rational mixed
strategies certified to be mutual best responses—no real numbers, no
fixed-point theorems, and no `ε`. The same rational simplex and pivoting engine
also supplies exact `von_neumann_minimax`, optimal transport
(`solveLawCoupling`), and the finite fundamental theorem of asset pricing.
[Lean source](Purelib/GameTheory/Bimatrix/LemkeHowson.lean#L210)

```lean
public def lemkeHowson (hm : 0 < m) (hn : 0 < n) (A B : Fin m → Fin n → Rational) :
    NashSolution A B
```

### Lean facades

| Area | Facade |
| --- | --- |
| Finite FTA and rational-function argument principle | `papers.RFAP.Chapters.Paper` |
| Gaussian-rational approximation and best approximants | `papers.RFAP.Chapters.Approximation` |
| Finite Laurent recurrence index comparison | `Purelib.Polynomial.Laurent.Toeplitz` |
| Matrix-valued Laurent–Toeplitz index & block recurrences | `Purelib.Polynomial.Laurent.Matrix` |
| Scalar Laurent boundary-crossing index jumps | `Purelib.Polynomial.Laurent.Crossing` |
| Constructive finite spectral flow, Maslov index & bulk–boundary | `Purelib.LinearAlgebra.SpectralFlow` |
| 2D Chern numbers & bulk–boundary via rational algebra | `Purelib.Topology.Chern` |
| Analytic Berry holonomy & FHS Chern comparisons | `Purelib.Topology.Chern.Analytic` |
| Quantitative transcendence of `e`, `pi`, `e^alpha`, `cos`, `sin`, `log` | `Purelib.NumberTheory.Transcendence` |
| Complex continued logarithms | `papers.CCL.Chapters.Paper` |
| Finite constructive measure theory, optimal transport & no-arbitrage | `Purelib.Measure` |
| Exact rational Nash equilibria & minimax | `Purelib.GameTheory.Bimatrix.LemkeHowson`, `Purelib.GameTheory.ZeroSum` |
| Rational linear programming, strong duality & Stiemke | `Purelib.LinearAlgebra.LinearProgramming.Duality`, `Purelib.LinearAlgebra.LinearProgramming.Stiemke` |
| Hyperelliptic periods (curve-only) | `Purelib.Riemann` |
| Superelliptic curves & periods (arbitrary degree & genus) | `Purelib.Curves.Superelliptic` |
| Arbitrary-genus Picard–Lefschetz & Gauss–Manin | `Purelib.Curves.Hyperelliptic` |
| Legendre monodromy, Gauss–Manin & based-loop classification | `Purelib.Curves.Legendre` |
| Finite braid and knot constructions | `Purelib.Topology.Knot` |
| Constructive Poncelet closure & 3-parameter elliptic curves | `Purelib.Geometry.Poncelet`, `Purelib.Curves.Elliptic` |
| Constructive analytic & meromorphic continuation | `Purelib.Calculus.Analytic` |
| *Divine Proportions* | [facade](formalisations/DivineProportions/DivineProportions.lean) |
| Euclidean rational rotations | [facade](formalisations/RationalRotations/RationalRotations.lean) |
| Minkowski rational rotations | [facade](formalisations/MinkowskiRotations/MinkowskiRotations.lean) |

### *Divine Proportions*

`formalisations/DivineProportions/Chapters/` formalises the finite constructive
content of N. J. Wildberger's *Divine Proportions: Rational Trigonometry to
Universal Geometry*, following the book's numbering. It accounts for all 121
numbered theorems, the worked examples, exercises, solved Problems 1–25,
Appendix A's curve catalogue, and Appendix B's ellipson geometry.

The development covers rational trigonometry, triangle and polygon identities,
centres, conics and curves, projective and finite-field geometry, isometries,
stars, applications, and higher-dimensional algebraic calculations. The
formalisation records and corrects errors in the printed text.

## Building and checking

On a fresh checkout, install the prerequisites in the
[tooling guide](scripts/README.md). Then prepare the checked Lean toolchain
and build the default targets from the repository root. Lean and Mathlib
versions are pinned in [lean-toolchain](lean-toolchain) and
[lakefile.lean](lakefile.lean).

```sh
scripts/run-lake.sh --prepare
scripts/run-lake.sh build
```

If you're editing one part of the library, you can build and lint the affected
modules by name. These commands check the rational fraction module.

```sh
scripts/run-lake.sh build +Purelib.Data.Rat.Fraction.Basic
scripts/run-lake.sh lint Purelib.Data.Rat.Fraction.Basic
```

The full suite builds the project, runs regressions and lint, audits proof
dependencies for axioms, and checks the compiled proofs with `con-leche` and
`con-ron`. Before running it, install the independent checkers by following the
[verification guide](docs/verification.md#full-integration-checks).

```sh
scripts/run-lake.sh build verify
```

If the axiom audit reports a failure, the
[tracing guide](docs/compiled-tracing.md) shows how to find the dependency that
introduced the axiom.

### Rebuilding the papers

From the repository root, run `scripts/build-papers.sh` to regenerate the four
RFAP and CCL PDFs with Tectonic. The rotation companions build separately.

```sh
tectonic formalisations/RationalRotations/IssuesAndOpenProblems.tex
tectonic formalisations/MinkowskiRotations/IssuesAndOpenProblems.tex
```

## Constructive engineering rules

Committed Lean changes must preserve the following properties:

- no `noncomputable` declarations, sections, or instances;
- no `classical` tactics, local instances, or choice shortcuts;
- direct constructive witnesses in preference to contradiction where
  reasonably possible;
- no proof route through infinite carriers, cardinality, compactness,
  completion, infinite series, or global enumeration;
- narrow, audited imports, with local replacements where upstream dependency
  closures cross the project boundary;
- empty transitive axiom closures for selected mathematical declarations,
  including private and generated proof dependencies;
- no new `native_decide` trust boundary and no resource-limit overrides such
  as `maxRecDepth` or `maxHeartbeats`; and
- `scripts/run-lake.sh build` passes without warnings.

The repository-level policy is recorded in [AGENTS.md](AGENTS.md).
