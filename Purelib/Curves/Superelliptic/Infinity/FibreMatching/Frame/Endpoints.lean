module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Frame
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation
import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Affine
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Fin.Bijection.Basic

/-!
# Endpoint labels of retained infinity and physical-frame comparisons

The same stored signed sample and physical vertex table recover their
actual source and target labels. Original endpoint program comparisons,
scalar cache readbacks and distinguishability preserve the component or
component/native carrier, both image channels and signed sheet action.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Vertices Mesh)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry (SignedSamples)

variable {sheets : Nat} {curve : Curve sheets}
  {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance curve.rootDegree}

namespace OuterRadius

namespace AffineSelection

variable {point : Canonical} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {unit : GeometricApproximation} {radicand : Canonical} {nonzero : radicand ≠ 0}
  {ordinary : Preparation.Prepared nonzero curve.rootDegree curve.sheetsAtLeastTwo}
  {family : CoherentRoot.Family ordinary.isolation.tracks} {outputs : ordinary.Outputs family}
  {localized : Residual.Global.Assignment.Preparation
    (Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo)}

namespace VertexComparison

variable {entry : AffineSelection curve point input apart unit radicand nonzero ordinary family outputs localized}
  {vertices : Vertices budget} {values : Vertices.Values vertices} {member : point ∈ vertices.coordinates}

/-- A retained image comparison determines its same physical sheet from the saved vertex value.

The two value comparisons use the same original paired image and cached
physical frame. Scalar cache readbacks and that frame's distinguishability
recover the selected index without another localization or classification.
-/
theorem selected_index_of_value (compared : VertexComparison entry vertices values member)
    (physical : Fin sheets)
    (agreement : NamedEquivalent entry.image.val.2.name
      (values.get (vertices.index point member physical)).name) :
    compared.selected.index = physical := by
  let actual := (vertices.cachedAt point member).2
  have selectedName := congrArg CoherentNamed.name
    ((values.get_eq (vertices.index point member compared.selected.index)).trans
      (vertices.value_index point member compared.selected.index))
  have physicalName := congrArg CoherentNamed.name
    ((values.get_eq (vertices.index point member physical)).trans
      (vertices.value_index point member physical))
  exact actual.frame.distinguish compared.selected.index physical
    ((compared.value.symm.trans agreement).transport selectedName physicalName)

end VertexComparison

end AffineSelection

section MatchedVertices

variable {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}

section SignedComparisons

variable {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
  {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
  {reversed : Bool} {sheet : Fin sheets}

namespace ParameterRoots.FibreMatchingAt

variable {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}

namespace SignedComparison

variable {matched : FibreMatchingAt roots inputs}

/-- The signed source-label law for a higher-power fibre comparison.

The original samples at time zero and the retained physical vertex table
identify the chosen infinity label with the stored inverse label.
-/
@[expose] def SourceLabelEquality : Prop :=
  ∀
    {sheets : Nat} {curve : Curve sheets}
    {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Budget cell clearance curve.rootDegree}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
    {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
    {reversed : Bool} {sheet : Fin sheets}
    {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
    {matched : FibreMatchingAt roots inputs}
    {sourceSamples : SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet 0 (by constructor <;> decide)}
    {values : Vertices.Values mesh.vertices} {vertexMember : point ∈ mesh.vertices.coordinates}
    (table : VertexTable matched mesh.vertices values vertexMember)
    (compared : SignedComparison matched sourceSamples),
    compared.choice.index = table.bijection.backward sheet

/-- The original signed source comparison reads its saved physical table's actual inverse label.

The supplied table and signed samples retain their original matching and
both image channels. The source endpoint program identifies the same
physical sheet internally; no native-label agreement is an input.
-/
theorem source_label : SourceLabelEquality := by
  intro sheets curve baseAmbient cell clearance budget prepared charts coefficients rows start retained extra
    payment point outside mesh edgeBank entry member coordinates reversed sheet requested roots inputs matched
    sourceSamples values vertexMember table compared
  have site : point = (Mesh.EdgeBank.signedKey entry reversed).1 :=
    compared.point_eq.trans ((entry.signedPoint_eq reversed 0).trans (Geometry.Rational.Affine.line_zero _ _))
  have cachedName : (values.get (mesh.vertices.index point vertexMember sheet)).name =
      (mesh.vertices.valueAt (Mesh.EdgeBank.signedKey entry reversed).1
        (entry.signedFirstMember reversed) sheet).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      ((mesh.vertices.value_index point vertexMember sheet).trans
        (mesh.vertices.valueAt_congr site vertexMember (entry.signedFirstMember reversed) sheet)))
  let endpoint := SignedSamples.source_equivalent budget mesh edgeBank entry member
    coordinates reversed sheet sourceSamples
  have value : NamedEquivalent (matched.matching.get compared.choice.index).image.val.2.name
      (values.get (mesh.vertices.index point vertexMember sheet)).name :=
    (compared.value.trans endpoint).transport rfl cachedName.symm
  have selected := AffineSelection.VertexComparison.selected_index_of_value
    (table.get compared.choice.index) sheet value
  have physical : table.bijection.forward compared.choice.index = sheet :=
    (table.forward_eq compared.choice.index).trans selected
  exact (table.bijection.backward_forward compared.choice.index).symm.trans
    (congrArg table.bijection.backward physical)

/-- The signed target-label law for a higher-power fibre comparison.

The original samples at time one and the retained physical vertex table
identify the chosen infinity label with the stored inverse label.
-/
@[expose] def TargetLabelEquality : Prop :=
  ∀
    {sheets : Nat} {curve : Curve sheets}
    {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Budget cell clearance curve.rootDegree}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
    {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
    {reversed : Bool} {sheet : Fin sheets}
    {requested : Nat} {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
    {matched : FibreMatchingAt roots inputs}
    {targetSamples : SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet 1 (by constructor <;> decide)}
    {values : Vertices.Values mesh.vertices} {vertexMember : point ∈ mesh.vertices.coordinates}
    (table : VertexTable matched mesh.vertices values vertexMember)
    (compared : SignedComparison matched targetSamples),
    compared.choice.index = table.bijection.backward ((Mesh.EdgeBank.signedMatching entry reversed).forward sheet)

/-- The original signed target comparison reads the saved inverse label at its actual forward target sheet.

Both traversal directions use the same stored signed matching. Its actual
target program and the saved physical vertex values identify the target
sheet while retaining the supplied infinity matching and sample owners.
-/
theorem target_label : TargetLabelEquality := by
  intro sheets curve baseAmbient cell clearance budget prepared charts coefficients rows start retained extra
    payment point outside mesh edgeBank entry member coordinates reversed sheet requested roots inputs matched
    targetSamples values vertexMember table compared
  let target := (Mesh.EdgeBank.signedMatching entry reversed).forward sheet
  have site : point = (Mesh.EdgeBank.signedKey entry reversed).2 :=
    compared.point_eq.trans ((entry.signedPoint_eq reversed 1).trans (Geometry.Rational.Affine.line_one _ _))
  have cachedName : (values.get (mesh.vertices.index point vertexMember target)).name =
      (mesh.vertices.valueAt (Mesh.EdgeBank.signedKey entry reversed).2
        (entry.signedLastMember reversed) target).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      ((mesh.vertices.value_index point vertexMember target).trans
        (mesh.vertices.valueAt_congr site vertexMember (entry.signedLastMember reversed) target)))
  let endpoint := SignedSamples.target_equivalent budget mesh edgeBank entry member
    coordinates reversed sheet targetSamples
  have value : NamedEquivalent (matched.matching.get compared.choice.index).image.val.2.name
      (values.get (mesh.vertices.index point vertexMember target)).name :=
    (compared.value.trans endpoint).transport rfl cachedName.symm
  have selected := AffineSelection.VertexComparison.selected_index_of_value
    (table.get compared.choice.index) target value
  have physical : table.bijection.forward compared.choice.index = target :=
    (table.forward_eq compared.choice.index).trans selected
  exact (table.bijection.backward_forward compared.choice.index).symm.trans
    (congrArg table.bijection.backward physical)

end SignedComparison

end ParameterRoots.FibreMatchingAt

namespace ReciprocalInputs.FibreMatchingAt

variable {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}

namespace SignedComparison

variable {matched : FibreMatchingAt inputs}

/-- The signed source-label law for a reciprocal fibre comparison.

The original samples at time zero and the retained physical vertex table
identify the chosen infinity label with the stored inverse label.
-/
@[expose] def SourceLabelEquality : Prop :=
  ∀
    {sheets : Nat} {curve : Curve sheets}
    {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Budget cell clearance curve.rootDegree}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
    {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
    {reversed : Bool} {sheet : Fin sheets}
    {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}
    {matched : FibreMatchingAt inputs}
    {sourceSamples : SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet 0 (by constructor <;> decide)}
    {values : Vertices.Values mesh.vertices} {vertexMember : point ∈ mesh.vertices.coordinates}
    (table : VertexTable matched mesh.vertices values vertexMember)
    (compared : SignedComparison matched sourceSamples),
    compared.choice.index = table.bijection.backward sheet

/-- The original signed source comparison reads its saved physical table's actual inverse label.

The supplied table and signed samples retain their original matching and
both image channels. The source endpoint program identifies the same
physical sheet internally; no native-label agreement is an input.
-/
theorem source_label : SourceLabelEquality := by
  intro sheets curve baseAmbient cell clearance budget prepared charts coefficients rows start retained extra
    payment point outside mesh edgeBank entry member coordinates reversed sheet one inputs matched
    sourceSamples values vertexMember table compared
  have site : point = (Mesh.EdgeBank.signedKey entry reversed).1 :=
    compared.point_eq.trans ((entry.signedPoint_eq reversed 0).trans (Geometry.Rational.Affine.line_zero _ _))
  have cachedName : (values.get (mesh.vertices.index point vertexMember sheet)).name =
      (mesh.vertices.valueAt (Mesh.EdgeBank.signedKey entry reversed).1
        (entry.signedFirstMember reversed) sheet).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      ((mesh.vertices.value_index point vertexMember sheet).trans
        (mesh.vertices.valueAt_congr site vertexMember (entry.signedFirstMember reversed) sheet)))
  let endpoint := SignedSamples.source_equivalent budget mesh edgeBank entry member
    coordinates reversed sheet sourceSamples
  have value : NamedEquivalent (matched.matching.get compared.choice.index).image.val.2.name
      (values.get (mesh.vertices.index point vertexMember sheet)).name :=
    (compared.value.trans endpoint).transport rfl cachedName.symm
  have selected := AffineSelection.VertexComparison.selected_index_of_value
    (table.get compared.choice.index) sheet value
  have physical : table.bijection.forward compared.choice.index = sheet :=
    (table.forward_eq compared.choice.index).trans selected
  exact (table.bijection.backward_forward compared.choice.index).symm.trans
    (congrArg table.bijection.backward physical)

/-- The signed target-label law for a reciprocal fibre comparison.

The original samples at time one and the retained physical vertex table
identify the chosen infinity label with the stored inverse label.
-/
@[expose] def TargetLabelEquality : Prop :=
  ∀
    {sheets : Nat} {curve : Curve sheets}
    {baseAmbient : Box} {cell : ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : RegionClearance curve.polynomial cell.box}
    {budget : Budget cell clearance curve.rootDegree}
    {prepared : RootProducts curve} {charts : ComponentCoordinates prepared}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {start : Nat} {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} {payment : OuterRadius retained extra}
    {point : Canonical} {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}
    {mesh : Mesh budget} {edgeBank : Mesh.EdgeBank mesh} {entry : Mesh.EdgeBank.Entry mesh.vertices}
    {member : entry ∈ edgeBank.entries} {coordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry}
    {reversed : Bool} {sheet : Fin sheets}
    {one : curve.infinityBasePower = 1} {inputs : payment.ReciprocalInputs point outside one}
    {matched : FibreMatchingAt inputs}
    {targetSamples : SignedSamples budget mesh edgeBank entry member coordinates
      reversed sheet 1 (by constructor <;> decide)}
    {values : Vertices.Values mesh.vertices} {vertexMember : point ∈ mesh.vertices.coordinates}
    (table : VertexTable matched mesh.vertices values vertexMember)
    (compared : SignedComparison matched targetSamples),
    compared.choice.index = table.bijection.backward ((Mesh.EdgeBank.signedMatching entry reversed).forward sheet)

/-- The original signed target comparison reads the saved inverse label at its actual forward target sheet.

Both traversal directions use the same stored signed matching. Its actual
target program and the saved physical vertex values identify the target
sheet while retaining the supplied infinity matching and sample owners.
-/
theorem target_label : TargetLabelEquality := by
  intro sheets curve baseAmbient cell clearance budget prepared charts coefficients rows start retained extra
    payment point outside mesh edgeBank entry member coordinates reversed sheet one inputs matched
    targetSamples values vertexMember table compared
  let target := (Mesh.EdgeBank.signedMatching entry reversed).forward sheet
  have site : point = (Mesh.EdgeBank.signedKey entry reversed).2 :=
    compared.point_eq.trans ((entry.signedPoint_eq reversed 1).trans (Geometry.Rational.Affine.line_one _ _))
  have cachedName : (values.get (mesh.vertices.index point vertexMember target)).name =
      (mesh.vertices.valueAt (Mesh.EdgeBank.signedKey entry reversed).2
        (entry.signedLastMember reversed) target).name :=
    congrArg CoherentNamed.name ((values.get_eq _).trans
      ((mesh.vertices.value_index point vertexMember target).trans
        (mesh.vertices.valueAt_congr site vertexMember (entry.signedLastMember reversed) target)))
  let endpoint := SignedSamples.target_equivalent budget mesh edgeBank entry member
    coordinates reversed sheet targetSamples
  have value : NamedEquivalent (matched.matching.get compared.choice.index).image.val.2.name
      (values.get (mesh.vertices.index point vertexMember target)).name :=
    (compared.value.trans endpoint).transport rfl cachedName.symm
  have selected := AffineSelection.VertexComparison.selected_index_of_value
    (table.get compared.choice.index) target value
  have physical : table.bijection.forward compared.choice.index = target :=
    (table.forward_eq compared.choice.index).trans selected
  exact (table.bijection.backward_forward compared.choice.index).symm.trans
    (congrArg table.bijection.backward physical)

end SignedComparison

end ReciprocalInputs.FibreMatchingAt

end SignedComparisons

end MatchedVertices

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
