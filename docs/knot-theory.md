# Constructive finite knot theory

The [knot-theory facade](../Purelib/Topology/Knot.lean) exposes an executable,
zero-axiom formalization of finite knot, link, braid, tangle, and 3-manifold
theory. Every construction is finite and computable, and every invariance or
separation proof avoids `propext`, `Classical.choice`, `Quot.sound`, and
general quotients.

## Braids, word problem, and Garside structure

- **Artin and Markov equivalence**:
  [Artin](../Purelib/Topology/Knot/Braid/Artin.lean) defines finite braid
  words, adjacent Artin relations, far commutation, and free cancellation.
  [Markov](../Purelib/Topology/Knot/Braid/Markov.lean) extends this with
  cyclic conjugation and positive/negative stabilization (`Markov.Equivalent`).
- **Word problem and Dehornoy order**:
  [WordProblem](../Purelib/Topology/Knot/Braid/WordProblem.lean) implements
  Dehornoy leftmost-endpoint handle reduction with proved Artin-equivalence
  soundness (`handleReduce_artin`, `artin_of_handleReduce_empty`), Dehornoy
  linear order signs (`dehornoySign`), and a typed decision certificate
  `checkBraidEqual` backed by writhe, permutation, Burau, and Hecke
  obstructions.
- **Garside half-twist and center**:
  [Garside](../Purelib/Topology/Knot/Braid/Garside.lean) constructs the
  fundamental half-twist `Δ_n` (`halfTwist`) and full twist `Δ_n²`
  (`fullTwist`) for arbitrary `n : Nat`, proving the `180°` conjugation law
  `halfTwist_conj`, centrality `fullTwist_central` (`Δ_n² ∈ Z(B_n)` for every
  `n` and every word), the order-reversing permutation `halfTwist_permutation`,
  purity `fullTwist_isPure` (`Δ_n² ∈ P_n`), and exact writhe `fullTwist_writhe`.
- **Component orbits**:
  [Orbits](../Purelib/Topology/Knot/Closure/Orbits.lean) computes the full
  cycle-orbit decomposition of arbitrary braid closures and proves invariance
  of component count and knothood under inversion, conjugation, and Artin
  equivalence.

## Spatial polygonal links, rational 3D geometry, and planar diagrams

- **Rational polygonal embeddings and local moves**:
  [Polygon](../Purelib/Topology/Knot/Spatial/Polygon.lean),
  [BraidClosure](../Purelib/Topology/Knot/Spatial/BraidClosure.lean), and
  [Moves](../Purelib/Topology/Knot/Spatial/Moves.lean) represent links as
  cyclic lists of rational points in `ℚ³` with exact edge-nondegeneracy and
  nonadjacent-segment separation certificates, realize any braid closure as a
  certified embedded polygon matching its permutation orbits, and realize Artin
  moves, conjugation, and stabilization by finite-support spatial moves.
- **Wildberger 3D rational geometry and `SO(3, ℚ)`**:
  [RationalGeometry](../Purelib/Topology/Knot/Spatial/RationalGeometry.lean)
  replaces transcendental angles, distances, and solid angles with exact
  rational quadrance, spread, cross, `orient3` signed tetrahedron volume,
  rational Rodrigues/Cayley rotations `SO(3, ℚ)`, and exact `SO(3, ℚ)`
  invariance of quadrance, spread, `orient3`, and spatial embeddings
  (`applyRotationLink`, `applyRotation_embedded`).
- **Rational 3D `Δ`-moves and generic rational projection**:
  [DeltaMove](../Purelib/Topology/Knot/Spatial/DeltaMove.lean) formalizes exact
  3D rational triangle moves (`DeltaStep`, `DeltaEquivalent`) with `SO(3, ℚ)`
  equivariance; [Projection](../Purelib/Topology/Knot/Spatial/Projection.lean)
  projects any embedded rational link along any generic rational axis
  `d ∈ ℚ³ \ {0}` (via rational orthonormal frames and exact determinant
  crossing predicates) directly to an oriented `LinkDiagram`
  (`projectToDiagram`), proving `SO(3, ℚ)` invariance
  (`projectToDiagram_rotation`).
- **3D cone linking, projected linking, `≤ 5`-stick unknottedness, and 6-stick trefoil**:
  [RationalLinking](../Purelib/Topology/Knot/Spatial/RationalLinking.lean)
  proves the exact discrete 3D tetrahedron Stokes coboundary law
  (`tetrahedron_pierce_coboundary`) over `ℚ` and defines `coneLinkingNumber`
  with proved `SO(3, ℚ)` invariance, apex independence, orientation-reversal
  laws, and `Δ`-move invariance (`coneLinkingNumber_delta_inv`).
  [ProjectedLinking](../Purelib/Topology/Knot/Spatial/ProjectedLinking.lean)
  defines `projectedInterLinking`, proves the distant-apex identity
  `coneLinkingNumber_eq_neg_projectedInterLinking`, universal symmetry
  (`projectedInterLinking_symm`, `coneLinkingNumber_symm`), and second-component
  `Δ`-move invariance (`coneLinkingNumber_delta_inv_second`).
  [StickNumber](../Purelib/Topology/Knot/Spatial/StickNumber.lean) proves that
  every embedded rational 4-stick or 5-stick polygon in `ℚ³` is unconditionally
  `Δ`-equivalent to a rational triangle from `EmbeddingCertificate` alone
  (`fourStick_embedded_deltaEquivalent_triangle`,
  `fiveStick_embedded_deltaEquivalent_triangle`, alongside direct generic
  contractions `fourStick_deltaEquivalent_triangle`,
  `fiveStick_deltaEquivalent_triangle`), certifies a genuine 6-stick integer
  trefoil in `ℤ³` (`sixStickTrefoil_certified`, `sixStickTrefoil_stickNumber_certified`),
  and defines rational height-extrema and spread-turning functionals.
- **Oriented planar diagrams and Reidemeister moves**:
  [Basic](../Purelib/Topology/Knot/Diagram/Basic.lean) and
  [Reidemeister](../Purelib/Topology/Knot/Diagram/Reidemeister.lean) represent
  oriented planar link diagrams by finite crossing/arc connectivity tables and
  formalize Reidemeister moves I, II, and III.
- **Gauss and Dowker–Thistlethwaite codes**:
  [GaussCode](../Purelib/Topology/Knot/Diagram/GaussCode.lean) extracts signed
  Gauss codes and Dowker–Thistlethwaite codes from diagrams, detects
  alternating diagrams, and reconstructs diagrams from Gauss codes.

## Polynomial, homological, and algebraic invariants

- **Laurent rings and matrices**:
  [Integer](../Purelib/Polynomial/Laurent/Integer.lean),
  [BivariateInt](../Purelib/Polynomial/Laurent/BivariateInt.lean), and
  [IntegerMatrix](../Purelib/Polynomial/Laurent/IntegerMatrix.lean) supply canonical finite
  integer Laurent polynomials `ℤ[t, t⁻¹]`, `ℤ[v^{±1}, z^{±1}]`, and square
  Laurent matrices with exact cofactor determinants (`Mat.det_mul`).
- **Kauffman bracket and Jones polynomial**:
  [Orbits](../Purelib/Topology/Knot/Invariants/KauffmanBracket/Orbits.lean),
  [Basic](../Purelib/Topology/Knot/Invariants/KauffmanBracket/Basic.lean),
  [SpanBound](../Purelib/Topology/Knot/Invariants/KauffmanBracket/SpanBound.lean),
  [LocalTangle](../Purelib/Topology/Knot/Invariants/KauffmanBracket/LocalTangle.lean),
  [Reidemeister](../Purelib/Topology/Knot/Invariants/KauffmanBracket/Reidemeister.lean),
  [SlideR3](../Purelib/Topology/Knot/Invariants/KauffmanBracket/SlideR3.lean),
  [Jones](../Purelib/Topology/Knot/Invariants/Jones.lean), and
  [BraidBridge](../Purelib/Topology/Knot/Invariants/Jones/BraidBridge.lean)
  prove full Reidemeister I, II, and III invariance of the normalized diagram
  Jones polynomial, disjoint-union multiplicativity (`jones_disjointUnion`),
  and the sharp Kauffman–Murasugi–Thistlethwaite span bound
  `span_jones_le_four_crossings` (`span (jones D) ≤ 4 * D.crossings` for any
  connected crossing diagram).
  [Pairings](../Purelib/Topology/Knot/Braid/TemperleyLieb/Pairings.lean) and
  [TemperleyLieb](../Purelib/Topology/Knot/Braid/TemperleyLieb.lean) provide
  an independent Markov-invariant braid-level `braidJones` via the
  Temperley–Lieb algebra and Markov trace, proved unconditionally equal to the
  diagram Jones polynomial on every braid closure
  (`braidDiagramJones_eq_braidJones`, `braidDiagramJones_markov`).
- **Burau, Alexander, Conway, HOMFLY-PT, and MFW bounds**:
  [Burau](../Purelib/Topology/Knot/Braid/Burau.lean) constructs the unreduced
  and reduced Burau representations with full Artin invariance,
  conjugation invariance, and stabilization block-determinant identities;
  [Alexander](../Purelib/Topology/Knot/Invariants/Alexander.lean) proves full
  Markov invariance of canonical Alexander polynomials (`alexanderPoly_markov`,
  `alexanderSymmetric_markov`) and knot determinants (`knotDet_markov`);
  [Hecke](../Purelib/Topology/Knot/Invariants/Homfly/Hecke.lean),
  [Homfly](../Purelib/Topology/Knot/Invariants/Homfly.lean), and
  [Markov](../Purelib/Topology/Knot/Invariants/Homfly/Markov.lean) implement
  the Iwahori–Hecke algebra and Ocneanu trace with full Markov invariance of
  the bivariate HOMFLY-PT and Conway polynomials (`homflyPoly_markov`,
  `conwayPoly_markov`);
  [MortonFranksWilliams](../Purelib/Topology/Knot/Invariants/MortonFranksWilliams.lean)
  proves the general Morton–Franks–Williams braid-index lower bound and its
  Markov invariance (`mfwLowerBound_le_strands`,
  `mfwLowerBound_le_strands_of_markov`).
- **Rational Khovanov homology**:
  [ChainComplex](../Purelib/Topology/Knot/Homology/Khovanov/ChainComplex.lean),
  [Khovanov](../Purelib/Topology/Knot/Homology/Khovanov.lean), and
  [Rank](../Purelib/LinearAlgebra/Matrix/Integral/Rank.lean) (sharing
  [Kernel](../Purelib/LinearAlgebra/Matrix/Integral/Kernel.lean) with
  [Sylvester](../Purelib/LinearAlgebra/Matrix/Integral/Sylvester.lean)) build
  the Bar-Natan cube of resolutions, prove exact circle-count correspondence
  (`stateCircleCount_eq_totalCircles`) and differential bidegree `(+1, 0)`
  (`diffBasis_homDeg`, `diffBasis_bidegree`), prove unconditional chain-level
  Jones categorification (`qToA_chainEulerQ`), prove the fraction-free
  rank-nullity bound `matRank_add_le_of_mul_zero`, and derive full
  homology-level Euler-characteristic categorification directly from
  `checkDSquaredZero` (`khovanovEulerQ_eq_chainEulerQ_of_dSquaredZero`,
  `qToA_khovanovEulerQ_of_dSquaredZero`).
- **Quandles, 2-cocycles, knot groups, and algebraic `SL₂` representations**:
  [Quandle](../Purelib/Topology/Knot/Invariants/Quandle.lean) and
  [Cocycle](../Purelib/Topology/Knot/Invariants/Cocycle.lean) define finite
  quandles (dihedral/Fox, Alexander, tetrahedral `Q_4`), coloring counts, and
  quandle 2-cocycle Boltzmann state sums with full Markov invariance.
  [Wirtinger](../Purelib/Topology/Knot/Group/Wirtinger.lean) connects finite
  groups (`S₃`, `A₄`, `S₄`, and the icosahedral 5-cycle conjugacy class in
  `A₅`) to conjugation quandles and Markov-invariant knot-group homomorphism
  counts.
  [SL2Rep](../Purelib/Topology/Knot/Group/SL2Rep.lean) implements exact `SL₂`
  matrix representations over `ℤ/pℤ`, `ℚ`, `ℚ(i)`, and the Eisenstein integer
  ring `ℤ[ω]`, constructs the universal parabolic `SL₂(ℤ/pℤ)` conjugation
  quandle `parabolicSL2Quandle` of size `(p² - 1) / 2` for every odd `p ≥ 3`
  with full Markov invariance (`parabolicSL2Count_markov`), computes exact
  integer 2-bridge Riley polynomials (`rileyPoly`, `rileyPolyFromCF`) with
  exact bidirectional characterization (`rileyPoly_iff`, `rileyPoly_spec`),
  certifies figure-eight Ptolemy / Thurston gluing witnesses over `ℤ[ω]` and
  `𝔽₇, 𝔽₁₃, 𝔽₁₉`, and proves universal A-polynomial vanishing and peripheral
  subgroup certificates (`trefoil_sl2_aPoly_zero`, `trefoil_sl2_peripheral`,
  `figureEight_sl2_aPoly_zero`, `figureEight_sl2_peripheral`) for `3₁` and `4₁`.
- **Milnor invariants and higher-order linking**:
  [Milnor](../Purelib/Topology/Knot/Invariants/Milnor.lean) implements the
  truncated degree-`≤ 3` Magnus algebra and Artin-invariant Milnor `μ`-invariants
  (`μ(i, j)` and triple `μ(i, j, k)`), certifying the Borromean rings as a
  non-trivial Brunnian link.
- **Arf and Vassiliev invariants**:
  [ArfAndVassiliev](../Purelib/Topology/Knot/Invariants/ArfAndVassiliev.lean)
  implements the Arf invariant via four independent routes (Brown–Arf quadratic
  form on Seifert matrices over `𝔽₂`, Conway `c₂ mod 2`, determinant `mod 8`,
  and Vassiliev `v₂ mod 2`), Markov- and Reidemeister-invariant Vassiliev
  invariants `v₂` and `v₃`, and the Jones-span crossing-number lower bound.

## Surfaces, tangles, operations, slice obstructions, and 3-manifolds

- **Seifert surfaces, signatures, and rational Tristram–Levine signatures**:
  [Seifert](../Purelib/Topology/Knot/Surface/Seifert.lean) computes Seifert
  matrices, canonical genus bounds, and symmetrized pairings;
  [Signature](../Purelib/Topology/Knot/Invariants/Signature.lean) computes
  Murasugi–Trotter signatures via fraction-free Lagrange congruence in
  [Sylvester](../Purelib/LinearAlgebra/Matrix/Integral/Sylvester.lean), proving
  constructive Sylvester's Law of Inertia (`sylvesterInertia_congruent`),
  general mirror signature antisymmetry (`knotSignature_mirror`), and mirror
  nullity invariance (`knotNullity_mirror`).
  [Hermitian](../Purelib/LinearAlgebra/Matrix/Integral/Hermitian.lean) and
  [TristramLevine](../Purelib/Topology/Knot/Invariants/TristramLevine.lean)
  parameterize the rational unit circle `S¹(ℚ)` via `(a² - b², 2ab) / (a² + b²)`
  to compute exact Tristram–Levine signatures and nullities `σ_K(a, b)` via
  realified `2m × 2m` symmetric congruence, proving homogeneity, conjugate
  symmetry, mirror antisymmetry (`tristramLevine_mirror`,
  `tristramLevineInertia_mirror`), and reduction to the Murasugi signature at
  `(1, 0)`.
- **Slice obstructions and Fox–Milnor**:
  [SliceObstructions](../Purelib/Topology/Knot/Invariants/SliceObstructions.lean)
  proves the general Fox–Milnor determinant-square theorem
  (`foxMilnor_det_isSquare`), provides explicit `FoxMilnorPolyWitness`
  certificates, and combines Murasugi and rational Tristram–Levine 4-ball genus
  bounds (`tristramLevineSliceBound`), Arf, and determinant tests into a typed
  slice screen.
- **Rational tangles and 2-bridge knots**:
  [Rational](../Purelib/Topology/Knot/Tangle/Rational.lean) formalizes Conway
  continued-fraction tangles, unimodular `2 × 2` matrices, Schubert 2-bridge
  classification and amphicheirality, Schubert's determinant theorem
  (`twoBridgeAlexanderRaw_evalNegOne`), and Murasugi–Shinohara signatures with
  general mirror antisymmetry.
- **Connected sums and satellite cabling**:
  [ConnectedSum](../Purelib/Topology/Knot/Operations/ConnectedSum.lean) and
  [Satellite](../Purelib/Topology/Knot/Operations/Satellite.lean) implement
  braid connected sums and `(p, q)`-cabling (`cableWord_append`,
  `cableWord_writhe`) with verification of Schubert's satellite Alexander
  formula.
- **Dedekind sums, rational `p/q`-Dehn surgery, lens spaces, and branched covers**:
  [DedekindSum](../Purelib/NumberTheory/DedekindSum.lean) defines exact
  rational Dedekind sums `dedekindSum` (`s(q, p)`) and integer-scaled sums
  `dedekindSum4p2` (`4 p² · s(q, p)`) and proves Dedekind reciprocity
  (`dedekindSum_reciprocity`, `dedekindSum_reciprocity_general`) constructively
  via finite lattice sums.
  [Surgery](../Purelib/Topology/Knot/Manifold/Surgery.lean) defines
  Markov-invariant Casson and Rokhlin `±1`-surgery invariants, rational
  `p/q`-Dehn surgery Casson–Walker invariants `λ(S³_{p/q}(K))` (using Dedekind
  sums and `Δ''_K(1)` with proved `±1/q`, `p/1`, projective-slope, and mirror
  antisymmetry laws), exact lens-space `L(p, q)` Reidemeister/Brody
  homeomorphism and homotopy classification (`lensHomeomorphic`,
  `lensUnorientedHomeomorphic`, `lensHomotopyEquivalent`), and `k`-fold
  branched cyclic cover homology orders `|H₁(Σ_k(K); ℤ)|` via Fox's circulant
  resultant and fraction-free Bareiss integer determinants
  ([Bareiss](../Purelib/LinearAlgebra/Matrix/Integral/Bareiss.lean)), with full
  Markov invariance (`branchedCoverOrder_markov`).
- **Torus-link families**:
  [Family](../Purelib/Topology/Knot/Torus/Family.lean) and
  [Linking](../Purelib/Topology/Knot/Torus/Linking.lean) prove the family-level
  torus knothood biconditional (`gcd(p, q) = 1`), the uniform pairwise linking
  formula `p·q / gcd(p, q)²`, and family Alexander/genus certificates.

## Worked examples and regressions

- **Certified knot and link table**:
  [Catalog](../Purelib/Examples/Topology/Knot/Catalog.lean) provides shared
  lightweight braid-closure fixtures, and
  [KnotTable](../Purelib/Examples/Topology/Knot/KnotTable.lean) packages a
  20-entry canonical table of knots and links with unified `KnotProfile`
  invariants and proves `canonicalTable_pairwise_markov_distinct` (all 190
  pairs are provably non-Markov-equivalent).
- **Regression suites**:
  `TestPurelib/Topology/Knot/*` (all wired into [TestPurelib.All](../TestPurelib/All.lean))
  exercise every subsystem above, including Khovanov categorification, Borromean
  Brunnianity, `A₅` detection of the determinant-1 Poincaré knot `T(3, 5)`,
  Poincaré homology sphere `Σ(2, 3, 5)` via four surgery/cover constructions,
  Garside centrality across `B_2`–`B_8`, and full knot-table separation.
