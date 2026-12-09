module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame.SignedComparisons
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Localization
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Fin.Bijection.Basic

open Purelib.Geometry

/-!
# Matched fibre comparisons at retained corners

Signed endpoint observations supply the comparison between the original corner occurrences.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.RootContinuation
open RootOwnerFrames (NameSelection)
open Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets}
  {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance curve.rootDegree}

namespace OuterRadius

section MatchedVertices

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}

section CornerJoins

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (PuncturedFaces)
open BranchGrid.PuncturedFaces
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

variable {chosenDepth : Nat} {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {grid : BranchGrid neighborhoods higher} {faces : PuncturedFaces grid}
  {frames : RootIsolation.Power.Grid.FrameBank grid.grid curve.rootDegree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

namespace ParameterRoots.FibreMatchingAt.SignedComparison

variable {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}

/-- Actual cross-cell corner programs select one shared infinity label and compare both original images.

The two original cell budgets, meshes, inverse banks and signed sample
families remain distinct. The original corner transport propagates the
physical sheet, while its actual root comparison identifies the named
endpoint programs. The same saved infinity matching fixes the backward
label, and the saved vertex identification separately retains the actual
mapped endpoint equality.
-/
def corner_images (cells : faces.CellMeshes edges) (refined : CellMeshes.Refinement cells chosenDepth)
    (exteriors : Exteriors refined) (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (identified : sewing.Vertices vertices)
    (first last : refined.Corner) (same : first.point = last.point)
    (matched : FibreMatchingAt roots inputs) (anchor : point = first.point)
    {firstEntry : Mesh.EdgeBank.Entry (refined.mesh first.face).vertices}
    {lastEntry : Mesh.EdgeBank.Entry (refined.mesh last.face).vertices}
    {firstMember : firstEntry ∈ (refined.moves first.face).entries}
    {lastMember : lastEntry ∈ (refined.moves last.face).entries}
    {firstCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh first.face) firstEntry}
    {lastCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh last.face) lastEntry}
    {firstReversed lastReversed : Bool} {initial : Fin sheets}
    {firstSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get first.face).budget.withDepthFloor (cells.get first.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh first.face) (refined.moves first.face) firstEntry firstMember firstCoordinates firstReversed
      initial 1 (by constructor <;> decide)}
    {lastSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get last.face).budget.withDepthFloor (cells.get last.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh last.face) (refined.moves last.face) lastEntry lastMember lastCoordinates lastReversed
      ((first.transport last same).forward ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial))
      0 (by constructor <;> decide)}
    (firstAt : SignedComparison matched firstSamples) (lastAt : SignedComparison matched lastSamples) :
    {_comparison : NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.1.name
        (matched.matching.get lastAt.choice.index).image.val.1.name ×
      NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.2.name
        (matched.matching.get lastAt.choice.index).image.val.2.name //
      firstAt.choice.index = lastAt.choice.index ∧
        identified.pointMap first.face (Mesh.EdgeBank.signedKey firstEntry firstReversed).2
          (firstEntry.signedLastMember firstReversed) ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward
            initial) =
        identified.pointMap last.face (Mesh.EdgeBank.signedKey lastEntry lastReversed).1
          (lastEntry.signedFirstMember lastReversed)
          ((first.transport last same).forward ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward
            initial))} := by
  have firstEnd : (Mesh.EdgeBank.signedKey firstEntry firstReversed).2 = first.point :=
    ((firstEntry.signedPoint_eq firstReversed 1).trans (Rational.Affine.line_one _ _)).symm.trans
      (firstAt.point_eq.symm.trans anchor)
  have lastStart : (Mesh.EdgeBank.signedKey lastEntry lastReversed).1 = last.point :=
    ((lastEntry.signedPoint_eq lastReversed 0).trans (Rational.Affine.line_zero _ _)).symm.trans
      (lastAt.point_eq.symm.trans (anchor.trans same))
  let endpoint := Corner.endpoint_equivalent cells refined first last same firstEntry lastEntry firstMember lastMember
    firstCoordinates lastCoordinates firstReversed lastReversed firstEnd lastStart initial firstSamples lastSamples
  let firstSource := Entry.Samples.geometric (mesh := refined.mesh first.face) (bank := refined.moves
    first.face)
    (member := firstMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside firstReversed (time := 1) (by constructor <;> decide))
      firstSamples
  let lastSource := Entry.Samples.geometric (mesh := refined.mesh last.face) (bank := refined.moves
    last.face)
    (member := lastMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside lastReversed (time := 0) (by constructor <;> decide)) lastSamples
  have owners := RootSelection.owner_eq_of_equivalent
    firstAt.selection lastAt.selection
    (GeometricApproximation.equivalent_of_named firstSource lastSource endpoint)
  have sameOwner : Power.Localization.ownerIndex firstAt.selection =
      Power.Localization.ownerIndex lastAt.selection :=
    Fin.ext (congrArg (fun index => index.val) owners)
  have labels : firstAt.choice.index = lastAt.choice.index :=
    firstAt.backward.trans
      ((congrArg matched.matching.bijection.backward sameOwner).trans lastAt.backward.symm)
  let target := (Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial
  let incoming := (first.transport last same).forward target
  have firstVertex := identified.pointMap_congr (firstFace := first.face) (lastFace := first.face)
    rfl firstEnd (firstEntry.signedLastMember firstReversed) first.member target
  have lastVertex := identified.pointMap_congr (firstFace := last.face) (lastFace := last.face)
    rfl lastStart (lastEntry.signedFirstMember lastReversed) last.member incoming
  have mapped := firstVertex.trans ((identified.corner_transport first last same target).trans lastVertex.symm)
  let firstImage := matched.matching.get firstAt.choice.index
  let lastImage := matched.matching.get lastAt.choice.index
  let bases := firstImage.baseEquivalent.trans lastImage.baseEquivalent.symm
  let values := firstAt.value.trans (endpoint.trans lastAt.value.symm)
  exact ⟨(bases, values), labels, mapped⟩

end ParameterRoots.FibreMatchingAt.SignedComparison

namespace ReciprocalInputs.FibreMatchingAt.SignedComparison

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

/-- Actual cross-cell corner programs select one shared infinity label and compare both original images.

The two original cell budgets, meshes, inverse banks and signed sample
families remain distinct. The original corner transport propagates the
physical sheet, while its actual root comparison identifies the named
endpoint programs. The same saved infinity matching fixes the backward
label, and the saved vertex identification separately retains the actual
mapped endpoint equality.
-/
def corner_images (cells : faces.CellMeshes edges) (refined : CellMeshes.Refinement cells chosenDepth)
    (exteriors : Exteriors refined) (sewing : exteriors.Sewing) (vertices : VertexBank refined)
    (identified : sewing.Vertices vertices)
    (first last : refined.Corner) (same : first.point = last.point)
    (matched : FibreMatchingAt inputs) (anchor : point = first.point)
    {firstEntry : Mesh.EdgeBank.Entry (refined.mesh first.face).vertices}
    {lastEntry : Mesh.EdgeBank.Entry (refined.mesh last.face).vertices}
    {firstMember : firstEntry ∈ (refined.moves first.face).entries}
    {lastMember : lastEntry ∈ (refined.moves last.face).entries}
    {firstCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh first.face) firstEntry}
    {lastCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh last.face) lastEntry}
    {firstReversed lastReversed : Bool} {initial : Fin sheets}
    {firstSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get first.face).budget.withDepthFloor (cells.get first.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh first.face) (refined.moves first.face) firstEntry firstMember firstCoordinates firstReversed
      initial 1 (by constructor <;> decide)}
    {lastSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get last.face).budget.withDepthFloor (cells.get last.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh last.face) (refined.moves last.face) lastEntry lastMember lastCoordinates lastReversed
      ((first.transport last same).forward ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial))
      0 (by constructor <;> decide)}
    (firstAt : SignedComparison matched firstSamples) (lastAt : SignedComparison matched lastSamples) :
    {_comparison : NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.1.name
        (matched.matching.get lastAt.choice.index).image.val.1.name ×
      NamedEquivalent (matched.matching.get firstAt.choice.index).image.val.2.name
        (matched.matching.get lastAt.choice.index).image.val.2.name //
      firstAt.choice.index = lastAt.choice.index ∧
        identified.pointMap first.face (Mesh.EdgeBank.signedKey firstEntry firstReversed).2
          (firstEntry.signedLastMember firstReversed) ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward
            initial) =
        identified.pointMap last.face (Mesh.EdgeBank.signedKey lastEntry lastReversed).1
          (lastEntry.signedFirstMember lastReversed)
          ((first.transport last same).forward ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward
            initial))} := by
  have firstEnd : (Mesh.EdgeBank.signedKey firstEntry firstReversed).2 = first.point :=
    ((firstEntry.signedPoint_eq firstReversed 1).trans (Rational.Affine.line_one _ _)).symm.trans
      (firstAt.point_eq.symm.trans anchor)
  have lastStart : (Mesh.EdgeBank.signedKey lastEntry lastReversed).1 = last.point :=
    ((lastEntry.signedPoint_eq lastReversed 0).trans (Rational.Affine.line_zero _ _)).symm.trans
      (lastAt.point_eq.symm.trans (anchor.trans same))
  let endpoint := Corner.endpoint_equivalent cells refined first last same firstEntry lastEntry firstMember lastMember
    firstCoordinates lastCoordinates firstReversed lastReversed firstEnd lastStart initial firstSamples lastSamples
  let firstSource := Entry.Samples.geometric (mesh := refined.mesh first.face) (bank := refined.moves
    first.face)
    (member := firstMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside firstReversed (time := 1) (by constructor <;> decide))
      firstSamples
  let lastSource := Entry.Samples.geometric (mesh := refined.mesh last.face) (bank := refined.moves
    last.face)
    (member := lastMember)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside lastReversed (time := 0) (by constructor <;> decide)) lastSamples
  have owners := RootSelection.owner_eq_of_equivalent
    firstAt.selection lastAt.selection
    (GeometricApproximation.equivalent_of_named firstSource lastSource endpoint)
  have sameOwner : Power.Localization.ownerIndex firstAt.selection =
      Power.Localization.ownerIndex lastAt.selection :=
    Fin.ext (congrArg (fun index => index.val) owners)
  have labels : firstAt.choice.index = lastAt.choice.index :=
    firstAt.backward.trans
      ((congrArg matched.matching.bijection.backward sameOwner).trans lastAt.backward.symm)
  let target := (Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial
  let incoming := (first.transport last same).forward target
  have firstVertex := identified.pointMap_congr (firstFace := first.face) (lastFace := first.face)
    rfl firstEnd (firstEntry.signedLastMember firstReversed) first.member target
  have lastVertex := identified.pointMap_congr (firstFace := last.face) (lastFace := last.face)
    rfl lastStart (lastEntry.signedFirstMember lastReversed) last.member incoming
  have mapped := firstVertex.trans ((identified.corner_transport first last same target).trans lastVertex.symm)
  let firstImage := matched.matching.get firstAt.choice.index
  let lastImage := matched.matching.get lastAt.choice.index
  let bases := firstImage.baseEquivalent.trans lastImage.baseEquivalent.symm
  let values := firstAt.value.trans (endpoint.trans lastAt.value.symm)
  exact ⟨(bases, values), labels, mapped⟩

end ReciprocalInputs.FibreMatchingAt.SignedComparison

end CornerJoins

end MatchedVertices

namespace AffineSelection.VertexComparison

variable {mesh : Mesh budget} {bank : Mesh.EdgeBank mesh} {edge : Entry mesh.vertices}
  {member : edge ∈ bank.entries} {coordinates : Entry.Coordinates mesh edge}
  {reversed : Bool}
  {values : Vertices.Values mesh.vertices}
  {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {unit : GeometricApproximation} {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}
  {localized : Residual.Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)}

/-- Both actual infinity-image channels agree with the supplied signed source-endpoint programs.

The selected physical sheet belongs to the same retained mesh frame.
The actual signed sample family's endpoint law compares its stored root
program with that frame, while its scalar input law supplies the original
base coordinate. Neither inverse bank nor endpoint program is rebuilt.
-/
def source_images
    {affine : AffineSelection curve (signedKey edge reversed).1 input apart unit radicand nonzero
      ordinary family outputs localized}
    (compared : VertexComparison affine mesh.vertices values (edge.signedFirstMember reversed))
    (retained : Entry.SignedSamples budget mesh bank edge member coordinates reversed compared.selected.index
      0 (by constructor <;> decide)) :
    NamedEquivalent affine.image.val.1.name
      (CoherentNamed.ofApproximation (Entry.Samples.input (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed (time := 0) (by constructor <;> decide))
          retained).toApproximation).name ×
    NamedEquivalent affine.image.val.2.name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed (time := 0) (by constructor <;> decide)) retained).name := by
  let actualInput := Entry.Samples.input (mesh := mesh) (bank := bank) (member := member)
    (inside := Entry.orientedTime_inside reversed (time := 0) (by constructor <;> decide)) retained
  have inputReadback (stage : Nat) : actualInput.sample stage = (signedKey edge reversed).1 :=
    (Entry.Samples.input_sample (mesh := mesh) (bank := bank) (member := member)
      (inside := Entry.orientedTime_inside reversed (time := 0) (by constructor <;> decide)) retained stage).trans
        ((edge.signedPoint_eq reversed 0).trans (Rational.Affine.line_zero _ _))
  let baseComparison := Geometric.Coherent.Comparison.exact_agreesWith
    (signedKey edge reversed).1 actualInput inputReadback
  let valueComparison := Entry.SignedSamples.source_equivalent budget mesh bank edge member coordinates
    reversed compared.selected.index retained
  have cachedName :
      (values.get (mesh.vertices.index (signedKey edge reversed).1
        (edge.signedFirstMember reversed) compared.selected.index)).name =
          (mesh.vertices.valueAt (signedKey edge reversed).1 (edge.signedFirstMember reversed)
            compared.selected.index).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      (mesh.vertices.value_index _ _ compared.selected.index))
  exact ⟨compared.base.trans baseComparison,
    (compared.value.transport rfl cachedName).trans valueComparison.symm⟩

/-- Both actual infinity-image channels agree with the supplied signed target-endpoint programs.

The incoming sheet is the original signed matching's stored preimage of
the selected target sheet. Its original forward inverse law recovers the
same physical target program for either traversal orientation. The actual
source inverse and both endpoint streams remain the supplied saved values.
-/
def target_images
    {affine : AffineSelection curve (signedKey edge reversed).2 input apart unit radicand nonzero
      ordinary family outputs localized}
    (compared : VertexComparison affine mesh.vertices values (edge.signedLastMember reversed))
    (retained : Entry.SignedSamples budget mesh bank edge member coordinates reversed
      ((signedMatching edge reversed).backward compared.selected.index) 1 (by constructor <;> decide)) :
    NamedEquivalent affine.image.val.1.name
      (CoherentNamed.ofApproximation (Entry.Samples.input (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed (time := 1) (by constructor <;> decide))
          retained).toApproximation).name ×
    NamedEquivalent affine.image.val.2.name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed (time := 1) (by constructor <;> decide)) retained).name := by
  let actualInput := Entry.Samples.input (mesh := mesh) (bank := bank) (member := member)
    (inside := Entry.orientedTime_inside reversed (time := 1) (by constructor <;> decide)) retained
  have inputReadback (stage : Nat) : actualInput.sample stage = (signedKey edge reversed).2 :=
    (Entry.Samples.input_sample (mesh := mesh) (bank := bank) (member := member)
      (inside := Entry.orientedTime_inside reversed (time := 1) (by constructor <;> decide)) retained stage).trans
        ((edge.signedPoint_eq reversed 1).trans (Rational.Affine.line_one _ _))
  let baseComparison := Geometric.Coherent.Comparison.exact_agreesWith
    (signedKey edge reversed).2 actualInput inputReadback
  let valueComparison := Entry.SignedSamples.target_equivalent budget mesh bank edge member coordinates reversed
    ((signedMatching edge reversed).backward compared.selected.index) retained
  let targetComparison := valueComparison.transport rfl
    (congrArg (fun sheet => (mesh.vertices.valueAt (signedKey edge reversed).2
      (edge.signedLastMember reversed) sheet).name)
      ((signedMatching edge reversed).forward_backward compared.selected.index))
  have cachedName :
      (values.get (mesh.vertices.index (signedKey edge reversed).2
        (edge.signedLastMember reversed) compared.selected.index)).name =
          (mesh.vertices.valueAt (signedKey edge reversed).2 (edge.signedLastMember reversed)
            compared.selected.index).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      (mesh.vertices.value_index _ _ compared.selected.index))
  exact ⟨compared.base.trans baseComparison,
    (compared.value.transport rfl cachedName).trans targetComparison.symm⟩

end AffineSelection.VertexComparison

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
