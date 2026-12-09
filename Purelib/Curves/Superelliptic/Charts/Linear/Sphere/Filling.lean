module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Surface.Sewing.AreaChainTests
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Tactic.Ring

/-!
# Closed edge readings on the linear chart sphere

The original signed face filling relates closed edge words to the boundary
readings of the same six saved faces. Face closure implies that the total
reading of a path depends only on its original two vertices. The same
retained triangulation has the Euler count of the empty differential family.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingRetraction
  (FaceTerm WordRoute faceValue wordValue wordValue_append wordValue_reverse)
open Purelib.Data.Gaussian

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The actual retained linear triangulation has Euler characteristic two. -/
theorem eulerCharacteristic_eq_two (saved : LinearCharts curve degree) :
    saved.indexed.triangulation.eulerCharacteristic = 2 := by
  have same := congrArg (fun bank : BoundaryCaps.Indexed Sphere.triangles =>
    bank.triangulation.eulerCharacteristic) saved.indexed_eq
  refine same.trans ?_
  change (5 : Int) - ((Sphere.indexed.triangulation.boundary.length +
    Sphere.indexed.triangulation.internalEdges.length : Nat) : Int) + (Sphere.triangles.length : Int) = 2
  rw [Sphere.closed, Sphere.internalEdges_length, Sphere.triangles_length]
  decide

/-- The actual linear chart triangulation has the Euler count of its original differential dimension.

The count reads the same retained triangulation. The empty differential
dimension concerns the original curve, including alternate retained degree shapes.
-/
theorem eulerCharacteristic_eq_two_sub_twice_differentialDimension (saved : LinearCharts curve degree) :
    saved.indexed.triangulation.eulerCharacteristic = (2 : Int) - 2 * (curve.differentialDimension : Int) := by
  rw [curve.differentialDimension_eq_zero_of_degree_one degree]
  exact saved.eulerCharacteristic_eq_two

/-- An empty boundary leaves no edge occurrence in the retained word route. -/
private theorem emptyRoute {saved : LinearCharts curve degree} {word : List (OrientedEdge 5)}
    (route : WordRoute saved.face [] word) : route.path = [] := by
  cases path : route.path with
  | nil => rfl
  | cons edge tail =>
      have member : edge ∈ route.path := path.symm ▸ List.mem_cons_self
      exact (Or.elim (route.supported edge member) List.not_mem_nil List.not_mem_nil).elim

/-- A signed correction of face boundaries reads zero when each original face reads zero. -/
private theorem correction_reading_eq_zero (saved : LinearCharts curve degree)
    (value : OrientedEdge 5 → Canonical) (faceClosed : ∀ face, wordValue value (saved.face face).boundary = 0) :
    ∀ terms : List (FaceTerm 6), faceValue saved.face value terms = 0
  | [] => rfl
  | term :: rest =>
      (congrArg₂ (fun head tail : Canonical => (term.1 : Canonical) * head + tail)
        (faceClosed term.2) (correction_reading_eq_zero saved value faceClosed rest)).trans
        ((congrArg (fun head : Canonical => head + 0) (Basic.mul_zero (term.1 : Canonical))).trans
          (Basic.zero_add 0))

/-- A closed original edge word has the value of its actual signed face filling. -/
theorem closedWord_reading_eq_correction (saved : LinearCharts curve degree)
    (word : List (OrientedEdge 5)) (supported : CutPath.Supported Sphere.sourceEdges word)
    {anchor : Fin 5} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    (value : OrientedEdge 5 → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    wordValue value word = faceValue saved.face value (saved.fill word supported closed).correction := by
  let route := saved.fill word supported closed
  have empty : wordValue value route.path = 0 := congrArg (wordValue value) (emptyRoute route)
  exact (route.value_eq value anti).trans
    ((congrArg (· + faceValue saved.face value route.correction) empty).trans (Basic.zero_add _))

/-- An antisymmetric reading closed on each original chart face vanishes on every supported closed word.

The proof evaluates the same retained signed face filling. Orientation
reversals and repeated occurrences remain in the original word and its
correction.
-/
theorem closedWord_reading_eq_zero (saved : LinearCharts curve degree)
    (word : List (OrientedEdge 5)) (supported : CutPath.Supported Sphere.sourceEdges word)
    {anchor : Fin 5} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    (value : OrientedEdge 5 → Canonical) (anti : ∀ edge, value edge.reverse = -value edge)
    (faceClosed : ∀ face, wordValue value (saved.face face).boundary = 0) : wordValue value word = 0 :=
  (saved.closedWord_reading_eq_correction word supported closed value anti).trans
    (correction_reading_eq_zero saved value faceClosed _)

/-- Every original closed atlas edge word has the integer boundary of its retained face filling.

The actual ordered signed face terms of `fill` give the integral
coefficients for every directed edge. In particular the empty cycle
family suffices for these closed words on the original indexed sphere.
-/
theorem closedWord_coefficient_eq_correction (saved : LinearCharts curve degree)
    (word : List (OrientedEdge 5)) (supported : CutPath.Supported Sphere.sourceEdges word)
    {anchor : Fin 5} (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    (selected : OrientedEdge 5) :
    AreaChainTests.coefficient selected word =
      AreaChainTests.faceCoefficient saved.face selected (saved.fill word supported closed).correction := by
  let route := saved.fill word supported closed
  have read := AreaChainTests.route_coefficient route selected
  have empty : AreaChainTests.coefficient selected route.path = 0 :=
    congrArg (AreaChainTests.coefficient selected) (emptyRoute route)
  exact read.trans
    ((congrArg (· + AreaChainTests.faceCoefficient saved.face selected route.correction) empty).trans
      (Int.zero_add _))

/-- Two supported paths with the same original endpoints have equal readings for a closed cochain.

Concatenating the first path with the reversed second path uses the
original edge occurrences. The closed-word result applies to that word
and keeps the same saved face bank.
-/
theorem path_readings_eq (saved : LinearCharts curve degree)
    {first second : List (OrientedEdge 5)} {start finish : Fin 5}
    (firstPath : PathEndpoints OrientedEdge.start OrientedEdge.finish first start finish)
    (secondPath : PathEndpoints OrientedEdge.start OrientedEdge.finish second start finish)
    (firstSupported : CutPath.Supported Sphere.sourceEdges first)
    (secondSupported : CutPath.Supported Sphere.sourceEdges second)
    (value : OrientedEdge 5 → Canonical) (anti : ∀ edge, value edge.reverse = -value edge)
    (faceClosed : ∀ face, wordValue value (saved.face face).boundary = 0) :
    wordValue value first = wordValue value second := by
  have zero := saved.closedWord_reading_eq_zero (first ++ CutPath.reverse second)
    (CutPath.supported_append firstSupported (CutPath.supported_reverse secondSupported))
    (firstPath.append (CutPath.reverse_endpoints secondPath)) value anti faceClosed
  rw [wordValue_append, wordValue_reverse value anti] at zero
  calc
    wordValue value first = (wordValue value first + -wordValue value second) + wordValue value second := by ring1
    _ = wordValue value second := (congrArg (· + wordValue value second) zero).trans (Basic.zero_add _)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
