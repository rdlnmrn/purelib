module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Original
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Primitive

/-!
# Exact sphere geometry and finite integration soundness

The two retained stereographic charts induce the original positive metric
and its actual Gaussian curvature one. Original eight-face coverage and
triangle/cap maps retain their true signed Jacobians and coefficient caches.
`Cells.Dissection.curvature_kernel_bound` proves the finite-test meaning of
the reduction: every independently chosen density-Jacobian polynomial and
canonical-kernel polynomial with the displayed pointwise residuals has the
derived squared moment discrepancy. Finite coefficient FTC and exact chord
cancellation establish the comparison; geometric-depth selection removes
only its auxiliary model remainder.

`Cells.Dissection.curvature_period_bound` uses polynomial tests of the
actual four retained quarter tangent forms and derives two copies of that
same four-quarter integral test. `period_word_twice` proves the literal
eight-face-to-two-period occurrence map, while the original retained
`Boundaries.Reductions.full_turn` derives one full turn for that same bank.
The integral-test reduction and period normalization therefore concern
those same original reduction entries.

The same original eight canonical quarter paths have independently scanned
lift `integerTurns 2`, equal to the independently enumerated octahedral Euler
characteristic. These laws retain the kernel and paths rather than assigning
a rational integral or constructing a completed real value. The facade has
no programme, refinement-output, Named or CCL dependency.
-/
