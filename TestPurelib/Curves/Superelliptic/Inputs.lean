module

import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart
import Purelib.Approximation.Gaussian.Process.Basic
public import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Differentials.PowerCurve
import Purelib.Curves.Hyperelliptic.Differentials.Value
public import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches
import Purelib.Curves.Superelliptic.Charts.Infinity
import Purelib.Curves.Superelliptic.Charts.PowerScaling
public import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Curves.Superelliptic.Differentials.Value
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Topology.Cells
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Nat.Coprime.Basic
public import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Power.Gaussian.Bezout
public import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.RootIsolation.FTA.Positive.CCL.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.Topology.BranchedCover.Attachment
import Purelib.Topology.BranchedCover.Ramified.Monodromy
import Purelib.Topology.BranchedCover.Ramified.Polygon
import Purelib.Topology.Chain.PathBoundary

/-! # Superelliptic inputs constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Polynomial
open Purelib.Topology.BranchedCover
open Purelib.Topology.Chain

open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent

/-- The three-sheet curve defined by the positive-degree polynomial `x^n - 1`.

The squarefree certificate is computed by the power-family Bézout constructor.
The coprimality certificate retains the supplied integer coefficients. -/
@[expose]
public def powerCurve (degree : Nat.Positive.RootDegree)
    (coprime : Nat.Coprime.Basic.CoprimeCertificate 3 degree.value) : CoprimeCurve 3 where
  polynomial := Power.Gaussian.rootPolynomial 1 degree
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 degree
  squarefree := Power.Gaussian.Squarefree.squarefree (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree
  degreeShape :=
    { degreePositive := by
        rw [Power.Gaussian.rootPolynomial_degree]
        exact degree.positive
      sheetsAtLeastTwo := by decide }
  coprime := by
    rw [Power.Gaussian.rootPolynomial_degree]
    exact coprime

/-- The squarefree linear equation `y³ = x - 1`. -/
@[expose]
public def linearCurve : CoprimeCurve 3 :=
  powerCurve ⟨1, by decide⟩ ⟨0, 1, by decide⟩

/-- The squarefree quadratic equation `y³ = x² - 1`. -/
@[expose]
public def quadraticCurve : CoprimeCurve 3 :=
  powerCurve ⟨2, by decide⟩ ⟨1, -1, by decide⟩

/-- The squarefree quartic equation `y³ = x⁴ - 1`. -/
@[expose]
public def quarticCurve : CoprimeCurve 3 :=
  powerCurve ⟨4, by decide⟩ ⟨-1, 1, by decide⟩

/-- The squarefree quintic equation `y³ = x⁵ - 1`. -/
@[expose]
public def quinticCurve : CoprimeCurve 3 :=
  powerCurve ⟨5, by decide⟩ ⟨2, -1, by decide⟩

/-- The linear squarefree input has no indexed differential. -/
private theorem linear_empty (differential : Differential linearCurve.toCurve) : False :=
  differential.degree_one_elim (Power.Gaussian.rootPolynomial_degree 1 ⟨1, by decide⟩)

/-- The original three-sheet linear input enumerates no differentials. -/
private theorem linear_enumeration_empty : linearCurve.toCurve.differentials = [] :=
  linearCurve.toCurve.differentials_eq_nil_of_degree_one (Power.Gaussian.rootPolynomial_degree 1 ⟨1, by decide⟩)

/-- The quadratic input has only the constant numerator over `y²`. -/
private theorem quadratic_ranges :
    quadraticCurve.toCurve.differentialCount 1 = 0 ∧
      quadraticCurve.toCurve.differentialCount 2 = 1 := by
  constructor <;> decide

/-- The quartic input has one `y` denominator and two `y²` denominator indices. -/
private theorem quartic_ranges :
    quarticCurve.toCurve.differentialCount 1 = 1 ∧
      quarticCurve.toCurve.differentialCount 2 = 2 := by
  constructor <;> decide

/-- The quintic input has one `y` denominator and three `y²` denominator indices. -/
private theorem quintic_ranges :
    quinticCurve.toCurve.differentialCount 1 = 1 ∧
      quinticCurve.toCurve.differentialCount 2 = 3 := by
  constructor <;> decide

/-- Degree five retains a `y²` differential whose numerator is quadratic. -/
@[expose]
public def quinticQuadratic : Differential quinticCurve.toCurve :=
  Differential.ofBound quinticCurve.toCurve ⟨1, by decide⟩ 2 (by decide)

/-- The largest quintic numerator retains its exact denominator and exponent. -/
private theorem quintic_quadratic_identity :
    quinticQuadratic.denominatorPower = 2 ∧ quinticQuadratic.exponent = 2 := ⟨rfl, rfl⟩

/-- A quartic input retains distinct monomials across its two denominator families. -/
private theorem quartic_mixed_denominators :
    (Differential.ofBound quarticCurve.toCurve ⟨0, by decide⟩ 0 (by decide)).denominatorPower = 1 ∧
      (Differential.ofBound quarticCurve.toCurve ⟨1, by decide⟩ 1 (by decide)).denominatorPower = 2 :=
  ⟨rfl, rfl⟩

/-- The non-coprime degree-three equation cannot be a three-sheet coprime input. -/
private theorem degree_three_excluded (curve : CoprimeCurve 3) (degreeThree : curve.polynomial.natDegree = 3) :
    False := by
  have residues := curve.degree_residue
  rw [degreeThree] at residues
  cases residues with
  | inl first => exact (by decide : (3 : Nat) % 3 ≠ 1) first
  | inr second => exact (by decide : (3 : Nat) % 3 ≠ 2) second

/-- Imported branch construction is indexed by the original polynomial. -/
private def retainedBranches :
    Purelib.RootIsolation.FTA.Positive.CCL.Basic.PositiveResult quarticCurve.polynomial :=
  quarticCurve.toCurve.branchRoots quarticCurve.toCurve.degreePositive

/-- All four retained degrees have a nonzero unit radicand at their infinity origin. -/
private theorem infinity_origins :
    (linearCurve.toCurve.infinityPolynomial 3).eval 0 = 1 ∧
      (quadraticCurve.toCurve.infinityPolynomial 3).eval 0 = 1 ∧
      (quarticCurve.toCurve.infinityPolynomial 3).eval 0 = 1 ∧
      (quinticCurve.toCurve.infinityPolynomial 3).eval 0 = 1 := by
  exact ⟨(linearCurve.toCurve.infinityPolynomial_origin 3 (by decide)).trans (by decide),
    (quadraticCurve.toCurve.infinityPolynomial_origin 3 (by decide)).trans (by decide),
    (quarticCurve.toCurve.infinityPolynomial_origin 3 (by decide)).trans (by decide),
    (quinticCurve.toCurve.infinityPolynomial_origin 3 (by decide)).trans (by decide)⟩

/-- A quintic affine sheet transports to the same retained polynomial's infinity equation. -/
private theorem quintic_infinity_transition (point root : Gaussian.Basic.Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ 3 = quinticCurve.polynomial.eval (point ^ 3)⁻¹) :
    (point ^ 5 * root) ^ 3 = (quinticCurve.toCurve.infinityPolynomial 3).eval point := by
  have retainedEquation : root ^ 3 = quinticCurve.polynomial.eval
      (point ^ quinticCurve.toCurve.infinityBasePower)⁻¹ := by
    rw [quinticCurve.infinityBasePower_eq]
    exact equation
  have transported := quinticCurve.toCurve.infinity_equation_auto point root pointNonzero retainedEquation
  rw [quinticCurve.infinityBasePower_eq, quinticCurve.infinityRootPower_eq] at transported
  exact transported

/-- The genus-zero double cover retains the same original linear polynomial. -/
@[expose]
public def linearDoubleCurve : Hyperelliptic.Basic.HyperellipticCurve 0 where
  polynomial := linearCurve.polynomial
  nonzero := linearCurve.nonzero
  squarefree := linearCurve.squarefree
  degreeShape := .odd (by decide)

/-- The genus-zero even double cover retains the same original quadratic polynomial. -/
private def quadraticDoubleCurve : Hyperelliptic.Basic.HyperellipticCurve 0 where
  polynomial := quadraticCurve.polynomial
  nonzero := quadraticCurve.nonzero
  squarefree := quadraticCurve.squarefree
  degreeShape := .even (by decide)

/-- The arbitrary-power infinity equation also transports an odd hyperelliptic input. -/
private theorem odd_double_infinity_transition (point root : Gaussian.Basic.Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ 2 = linearDoubleCurve.polynomial.eval (point ^ 2)⁻¹) :
    (point * root) ^ 2 = (linearDoubleCurve.infinityPolynomial 2).eval point := by
  have transported := linearDoubleCurve.infinity_equation 2 1 (by decide) point root pointNonzero equation
  simpa only [Charts.PowerScaling.rootCoordinate, pow_one] using transported

/-- Divided infinity powers transport an even hyperelliptic input with two infinity attachments. -/
private theorem even_double_infinity_transition (point root : Gaussian.Basic.Canonical) (pointNonzero : point ≠ 0)
    (equation : root ^ 2 = quadraticDoubleCurve.polynomial.eval point⁻¹) :
    (point * root) ^ 2 = (quadraticDoubleCurve.infinityPolynomial 1).eval point := by
  have equation' : root ^ 2 = quadraticDoubleCurve.polynomial.eval (point ^ 1)⁻¹ := by
    simpa only [pow_one] using equation
  have transported := quadraticDoubleCurve.infinity_equation 1 1 (by decide) point root pointNonzero equation'
  simpa only [Charts.PowerScaling.rootCoordinate, pow_one] using transported

/-- Ramification computes the primitive infinity powers for both double-cover degree shapes. -/
private theorem double_infinity_powers :
    linearDoubleCurve.infinityBasePower = 2 ∧ linearDoubleCurve.infinityRootPower = 1 ∧
      quadraticDoubleCurve.infinityBasePower = 1 ∧ quadraticDoubleCurve.infinityRootPower = 1 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The generic denominator ranges also give the empty differential families of both genus-zero double covers. -/
private theorem double_empty_dimensions :
    linearDoubleCurve.differentialDimension = 0 ∧ quadraticDoubleCurve.differentialDimension = 0 := by
  constructor <;> decide

/-- The three-sheet quintic infinity frame has the original sheet count and actual origin radicand. -/
private theorem quintic_infinity_owners :
    quinticCurve.toCurve.infinityFrame.degree = 3 ∧
      quinticCurve.toCurve.infinityFrame.polynomial = Power.Gaussian.rootPolynomial
        ((quinticCurve.toCurve.infinityPolynomial quinticCurve.toCurve.infinityBasePower).eval 0)
          quinticCurve.toCurve.rootDegree :=
  ⟨quinticCurve.toCurve.infinityFrame_degree, quinticCurve.toCurve.infinityFrame_polynomial⟩

/-- All four squarefree examples have the genus counts from their actual cell enumerations. -/
private theorem coprime_cell_genus_examples :
    linearCurve.cellGenus = 0 ∧ quadraticCurve.cellGenus = 1 ∧
      quarticCurve.cellGenus = 3 ∧ quinticCurve.cellGenus = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [CoprimeCurve.cellGenus_eq] <;> decide

/-- The generic differential range count equals the actual three-sheet polygon genus count. -/
private theorem differential_cell_dimension (curve : CoprimeCurve 3) :
    curve.toCurve.differentialDimension = curve.cellGenus :=
  curve.differentialDimension_eq.trans curve.cellGenus_eq.symm

/-- The quartic cover enumerates its five vertices, fifteen edges and six faces. -/
private theorem quartic_cells :
    quarticCurve.cellComplex.vertices.length = 5 ∧
      quarticCurve.cellComplex.edges.length = 15 ∧
      quarticCurve.cellComplex.faces.length = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CoprimeCurve.cellComplex_vertexCount]; decide
  · rw [CoprimeCurve.cellComplex_edgeCount]; decide
  · exact quarticCurve.cellComplex_faceCount

/-- The quintic cover enumerates its six vertices, eighteen edges and six faces. -/
private theorem quintic_cells :
    quinticCurve.cellComplex.vertices.length = 6 ∧
      quinticCurve.cellComplex.edges.length = 18 ∧
      quinticCurve.cellComplex.faces.length = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CoprimeCurve.cellComplex_vertexCount]; decide
  · rw [CoprimeCurve.cellComplex_edgeCount]; decide
  · exact quinticCurve.cellComplex_faceCount

/-- Both degree residues have a connected link at their retained infinity vertex. -/
private theorem infinity_links :
    Fin.Bijection.IsSingleCycle
      (Ramified.Polygon.vertexLink quarticCurve.basePositive quarticCurve.lowerBijection quarticCurve.infinityVertex) ∧
    Fin.Bijection.IsSingleCycle
      (Ramified.Polygon.vertexLink quinticCurve.basePositive quinticCurve.lowerBijection quinticCurve.infinityVertex) :=
  ⟨quarticCurve.vertexLink_isSingleCycle quarticCurve.infinityVertex,
    quinticCurve.vertexLink_isSingleCycle quinticCurve.infinityVertex⟩

/-- Every actual quintic face has zero integral vertex boundary. -/
private theorem quintic_face_boundary (face : Attachment.Face 3) (vertex : Fin quinticCurve.baseCount) :
    PathBoundary.wordBoundaryAt Ramified.Polygon.edgeStart
      (Ramified.Polygon.edgeFinish quinticCurve.basePositive)
      (quinticCurve.cellComplex.faceBoundary face).edges vertex = 0 :=
  quinticCurve.face_boundary_zero face vertex

/-- Opposite quartic hemisphere occurrences retain the same original lifted edge. -/
private theorem quartic_paired_occurrences (base : Fin quarticCurve.baseCount) (sheet : Fin 3) :
    (quarticCurve.cellComplex.faceBoundary { hemisphere := .upper, lift := sheet }).edgeAt base =
      (quarticCurve.cellComplex.faceBoundary
        { hemisphere := .lower, lift := (quarticCurve.lowerBijection base).backward sheet }).edgeAt base :=
  Ramified.Polygon.pairedFaceOccurrences quarticCurve.basePositive quarticCurve.lowerBijection base sheet

/-- The genus-zero enumeration is empty and the quadratic skips its empty first family. -/
private theorem empty_and_quadratic_enumerations :
    linearCurve.toCurve.differentials = [] ∧
      quadraticCurve.toCurve.differentials.map (fun differential =>
        (differential.denominatorPower, differential.exponent)) = [(2, 0)] := by
  constructor <;> decide

/-- Consecutive quartic indices enumerate both original denominator families in order. -/
private theorem quartic_monomial_enumeration :
    quarticCurve.toCurve.differentials.map (fun differential =>
      (differential.denominatorPower, differential.exponent)) = [(1, 0), (2, 0), (2, 1)] := by
  decide

/-- Consecutive quintic indices retain all three quadratic-denominator monomials. -/
private theorem quintic_monomial_enumeration :
    quinticCurve.toCurve.differentials.map (fun differential =>
      (differential.denominatorPower, differential.exponent)) = [(1, 0), (2, 0), (2, 1), (2, 2)] := by
  decide

/-- The original squarefree quartic polynomial also defines a genus-one double cover. -/
@[expose]
public def quarticDoubleCurve : Hyperelliptic.Basic.HyperellipticCurve 1 where
  polynomial := quarticCurve.polynomial
  nonzero := quarticCurve.nonzero
  squarefree := quarticCurve.squarefree
  degreeShape := .even (by decide)

/-- The original squarefree quintic polynomial also defines a genus-two double cover. -/
private def quinticDoubleCurve : Hyperelliptic.Basic.HyperellipticCurve 2 where
  polynomial := quinticCurve.polynomial
  nonzero := quinticCurve.nonzero
  squarefree := quinticCurve.squarefree
  degreeShape := .odd (by decide)

/-- The common ramification formula recovers both genus-zero and both positive-genus double-cover dimensions. -/
private theorem double_power_dimensions :
    linearDoubleCurve.differentialDimension = 0 ∧ quadraticDoubleCurve.differentialDimension = 0 ∧
      quarticDoubleCurve.differentialDimension = 1 ∧ quinticDoubleCurve.differentialDimension = 2 :=
  ⟨linearDoubleCurve.differentialDimension_eq, quadraticDoubleCurve.differentialDimension_eq,
    quarticDoubleCurve.differentialDimension_eq, quinticDoubleCurve.differentialDimension_eq⟩

/-- A quintic standard differential retains exponent one and denominator one on that same original curve. -/
private theorem double_power_monomial :
    let standard : Hyperelliptic.Differentials.Basic.Differential 2 := ⟨⟨1, by decide⟩⟩
    (standard.onCurve quinticDoubleCurve).exponent = 1 ∧
      (standard.onCurve quinticDoubleCurve).denominatorPower = 1 := by
  intro standard
  exact ⟨standard.onCurve_exponent quinticDoubleCurve,
    standard.onCurve_denominatorPower quinticDoubleCurve⟩

/-- Curve-owned double-cover differentials round trip through the original standard family. -/
private theorem double_power_roundTrip (differential : Differential quarticDoubleCurve) :
    (Hyperelliptic.Differentials.Basic.Differential.ofCurve quarticDoubleCurve differential).onCurve
      quarticDoubleCurve = differential :=
  Hyperelliptic.Differentials.Basic.Differential.onCurve_ofCurve quarticDoubleCurve differential

/-- A transported double-cover index constructs exactly the original coefficient process. -/
private theorem double_power_coefficient (differential : Hyperelliptic.Differentials.Basic.Differential 2)
    (point : Gaussian.Basic.Canonical) (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    (differential.onCurve quinticDoubleCurve).coefficient (CoherentNamed.Coherence.exact point) sheet apart =
      Hyperelliptic.Differentials.Value.differentialValue differential point sheet apart := by
  unfold Differential.coefficient
  rw [differential.onCurve_exponent quinticDoubleCurve,
    differential.onCurve_denominatorPower quinticDoubleCurve]
  rfl

/-- The quadratic-over-square quintic coefficient retains two actual readings of its original sheet.

Both denominator states are recovered from the output state, and the
possible candidate is their successive quotient with the exact numerator. -/
private theorem quintic_quadratic_coefficient_readings (point : Gaussian.Basic.Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (state : (quinticQuadratic.coefficient (CoherentNamed.Coherence.exact point) sheet apart).name.process.State)
    {candidate : Gaussian.Basic.Canonical}
    (possible : (quinticQuadratic.coefficient (CoherentNamed.Coherence.exact point) sheet apart).name.process.Possible
      state candidate) :
    ∃ first second : Gaussian.Basic.Canonical,
      sheet.name.process.Possible state.1.2 first ∧
      sheet.name.process.Possible state.2 second ∧
      candidate = (point ^ 2 / first) / second := by
  rcases quinticQuadratic.coefficient_exact_possible_components point sheet apart state possible with
    ⟨readings, readingsPossible, equal⟩
  exact ⟨readings ⟨0, by decide⟩, readings ⟨1, by decide⟩,
    readingsPossible ⟨0, by decide⟩, readingsPossible ⟨1, by decide⟩, equal⟩

/-- The mixed-family quintic coefficient uses the original sheet lower quadrance squared. -/
private theorem quintic_quadratic_coefficient_bound (point : Gaussian.Basic.Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    (quinticQuadratic.coefficient (CoherentNamed.Coherence.exact point) sheet apart).name.process.centerBound =
      Gaussian.Norm.Basic.normSq point ^ 2 / apart.certificate.lowerSq ^ 2 :=
  quinticQuadratic.coefficient_centerBound (CoherentNamed.Coherence.exact point) sheet apart

end TestPurelib.Curves.Superelliptic.Inputs
