module

public import Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original common-parameter maps after interior subdivision

Both original chart maps are retained before producing target entries. Each
actual child or untouched target face executes its original bounded parent's
map and factor, with exact stored-input transports.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
  (ofEdge originalFace oldFace oldFace_not_child originalFace_oldFace oldFace_readback childFace childPosition
    faces_parent oldCorner edgeCorner edgeCorner_source edgeCorner_next edgeCorner_unchanged edgeCorner_previous
    firstCorner firstCorner_previous_source cornerFiber newOrder orders orders_oldVertex orders_newVertex halfCorner
    oldInternalIndex incidence incidence_oldInternal incidence_radial manifold radialCorner radialIndex)
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex newVertex)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceInputs : VectorData FaceData (faceCount + 1)}
  {sourceGluing : Surface.Triangulation.Gluing owner}
  {sourceOrders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {sourceSurface : Surface.Triangulation.Manifold sourceGluing sourceOrders}
  {original : Realization sourceSurface sourceInputs} {selected : Fin owner.internalEdges.length}
  {edge : Segment sourceInputs sourceSurface.incidence selected} {parameter : Rational}

/-- Read each target chart's exact unchanged original face parent index. -/
@[expose] def originalIndex (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (index : Fin (faceCount + 3)) : Fin (faceCount + 1) :=
  if index.val < 2 then (checked.corner (.interior selected false)).face
  else if index.val < 4 then (checked.corner (.interior selected true)).face
  else originalFace checked selected index

/-- Each child reads the same exact original face index for its selected cell orientation. -/
theorem originalIndex_child (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) (half : Fin 2) :
    originalIndex checked selected (childFace checked selected (childPosition parent half)) =
      (checked.corner (.interior selected parent)).face := by
  cases parent
  · dsimp only [originalIndex]
    rewrite [ite_eq_left (show (childFace checked selected (childPosition false half)).val < 2 from half.isLt)]
    rfl
  · have notFirst : ¬ (childFace checked selected (childPosition true half)).val < 2 := by
      change ¬ half.val + 2 < 2
      omega0
    have second : (childFace checked selected (childPosition true half)).val < 4 := by
      change half.val + 2 < 4
      omega0
    dsimp only [originalIndex]
    rewrite [ite_eq_right notFirst, ite_eq_left second]
    rfl

/-- Every untouched target chart reads its exact unchanged original bounded face index. -/
theorem originalIndex_oldFace (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    originalIndex checked selected (oldFace checked selected index) = index := by
  have notChild := oldFace_not_child checked selected index notFirst notSecond
  have notFirstChild : ¬ (oldFace checked selected index).val < 2 := by omega0
  dsimp only [originalIndex]
  rewrite [ite_eq_right notFirstChild, ite_eq_right notChild, originalFace_oldFace]
  rfl

/-- Each actual half-cell orientation reads its same exact original selected face parent index. -/
theorem originalIndex_halfCorner (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (half : Fin 2) (reversed : Bool) :
    originalIndex checked selected (halfCorner checked selected half reversed).face =
      (checked.corner (.interior selected reversed)).face := by
  cases reversed
  · change originalIndex checked selected (childFace checked selected (childPosition false half)) = _
    exact originalIndex_child checked selected false half
  · change originalIndex checked selected
      (childFace checked selected (childPosition true (if half.val = 0 then 1 else 0))) = _
    exact originalIndex_child checked selected true (if half.val = 0 then 1 else 0)

/-- Each actual target face retains the precise Gram form of its original selected or untouched chart. -/
theorem input_form_original (value : Interior original.bank sourceSurface.incidence selected edge)
    (index : Fin (faceCount + 3)) :
    (value.inputs index).form = (sourceInputs (originalIndex sourceSurface.incidence selected index)).form := by
  rewrite [value.input_eq index]
  by_cases first : index.val < 2
  · dsimp only [dataAt, originalIndex]
    rewrite [dite_eq_left first, ite_eq_left first]
    rfl
  · by_cases second : index.val < 4
    · dsimp only [dataAt, originalIndex]
      rewrite [dite_eq_right first, ite_eq_right first, dite_eq_left second, ite_eq_left second]
      rfl
    · dsimp only [dataAt, originalIndex]
      rewrite [dite_eq_right first, ite_eq_right first, dite_eq_right second, ite_eq_right second]
      rfl

/-- Each original selected chart map retains its original parent determinant and the same common target parameter. -/
@[expose] def SourceMap (inputs : VectorData FaceData (faceCount + 1))
    (checked : Surface.Triangulation.Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parameter : Rational) (parent : Bool) : Type :=
  Pair.ParameterMap Rational (inputs (checked.corner (.interior selected parent)).face).form.determinant parameter

/-- Read the same original parent map on the canonical target chart before its stored-input transport. -/
@[expose] def parameterOnData (common : CommonParameter original.bank parameter)
    (firstPoint secondPoint : Point Rational)
    (firstMap : SourceMap sourceInputs sourceSurface.incidence selected parameter false)
    (secondMap : SourceMap sourceInputs sourceSurface.incidence selected parameter true)
    (index : Fin (faceCount + 3)) :
    Pair.ParameterMap Rational
      (dataAt sourceInputs sourceSurface.incidence selected firstPoint secondPoint index).form.determinant
      parameter := by
  by_cases first : index.val < 2
  · have same : (dataAt sourceInputs sourceSurface.incidence selected firstPoint secondPoint index).form.determinant =
        (sourceInputs (sourceSurface.incidence.corner (.interior selected false)).face).form.determinant := by
      dsimp only [dataAt]
      rewrite [dite_eq_left first]
      rfl
    exact Pair.ParameterMap.castSource same.symm firstMap
  · by_cases second : index.val < 4
    · have same : (dataAt sourceInputs sourceSurface.incidence selected firstPoint secondPoint index).form.determinant =
          (sourceInputs (sourceSurface.incidence.corner (.interior selected true)).face).form.determinant := by
        dsimp only [dataAt]
        rewrite [dite_eq_right first, dite_eq_left second]
        rfl
      exact Pair.ParameterMap.castSource same.symm secondMap
    · have same : (dataAt sourceInputs sourceSurface.incidence selected firstPoint secondPoint index).form.determinant =
          (sourceInputs (originalFace sourceSurface.incidence selected index)).form.determinant := by
        dsimp only [dataAt]
        rewrite [dite_eq_right first, dite_eq_right second]
        rfl
      exact Pair.ParameterMap.castSource same.symm
        (common.maps.get (originalFace sourceSurface.incidence selected index))

/-- Each canonical target map consumes the same retained factor at its exact original parent index. -/
theorem parameterOnData_factor (common : CommonParameter original.bank parameter)
    (firstPoint secondPoint : Point Rational)
    (firstMap : SourceMap sourceInputs sourceSurface.incidence selected parameter false)
    (secondMap : SourceMap sourceInputs sourceSurface.incidence selected parameter true)
    (first_eq : firstMap = common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
    (second_eq : secondMap = common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face)
    (index : Fin (faceCount + 3)) :
    (parameterOnData common firstPoint secondPoint firstMap secondMap index).factor =
      (common.maps.get (originalIndex sourceSurface.incidence selected index)).factor := by
  dsimp only [parameterOnData]
  split
  · rename_i first
    rewrite (config := {transparency := .default}) [Pair.ParameterMap.castSource_factor, first_eq]
    dsimp only [originalIndex]
    rewrite [ite_eq_left first]
    rfl
  · rename_i notFirst
    split
    · rename_i second
      rewrite (config := {transparency := .default}) [Pair.ParameterMap.castSource_factor, second_eq]
      dsimp only [originalIndex]
      rewrite [ite_eq_right notFirst, ite_eq_left second]
      rfl
    · rename_i notSecond
      rewrite [Pair.ParameterMap.castSource_factor]
      dsimp only [originalIndex]
      rewrite [ite_eq_right notFirst, ite_eq_right notSecond]
      rfl

/-- Transport the same retained original map through the target chart's exact stored-input equality. -/
@[expose] def parameterAt (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter)
    (firstMap : SourceMap sourceInputs sourceSurface.incidence selected parameter false)
    (secondMap : SourceMap sourceInputs sourceSurface.incidence selected parameter true)
    (index : Fin (faceCount + 3)) : Pair.ParameterMap Rational (value.inputs index).form.determinant parameter :=
  Pair.ParameterMap.castSource (congrArg (fun input => input.form.determinant) (value.input_eq index)).symm
    (parameterOnData common edge.point value.opposite.point firstMap secondMap index)

/-- Every stored-input map transport executes the exact original retained factor. -/
theorem parameterAt_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter)
    (firstMap : SourceMap sourceInputs sourceSurface.incidence selected parameter false)
    (secondMap : SourceMap sourceInputs sourceSurface.incidence selected parameter true)
    (first_eq : firstMap = common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
    (second_eq : secondMap = common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face)
    (index : Fin (faceCount + 3)) :
    (parameterAt value common firstMap secondMap index).factor =
      (common.maps.get (originalIndex sourceSurface.incidence selected index)).factor :=
  (Pair.ParameterMap.castSource_factor _ _).trans
    (parameterOnData_factor common edge.point value.opposite.point firstMap secondMap first_eq second_eq index)

/-- Materialize all target maps once after capturing both original selected face maps. -/
@[expose] def commonParameter (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) : CommonParameter (value.realization original).bank parameter :=
  let firstMap := common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face
  let secondMap := common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face
  let entries := parameterAt value common firstMap secondMap
  let maps := DependentVector.ofFn entries
  CommonParameter.ofMaps common.positive maps (fun index => by
    have same := congrArg Pair.ParameterMap.factor (DependentVector.ofFn_get entries index)
    have factor := parameterAt_factor value common firstMap secondMap rfl rfl index
    rewrite [same, factor]
    exact common.factor_positive (originalIndex sourceSurface.incidence selected index))

/-- Every target map executes the same original cached factor at its original face parent. -/
theorem commonParameter_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (index : Fin (faceCount + 3)) :
    ((value.commonParameter common).maps.get index).factor =
      (common.maps.get (originalIndex sourceSurface.incidence selected index)).factor := by
  unfold commonParameter CommonParameter.ofMaps
  rewrite [DependentVector.ofFn_get]
  exact parameterAt_factor value common _ _ rfl rfl index

/-- Each target corner evaluates its exact retained prepared face through the same original parent chart map. -/
theorem commonParameter_corner (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corner : Corner (ofEdge sourceSurface.incidence selected)) :
    (value.commonParameter common).corner corner =
      Lifted.transport
        (parameterOnData common edge.point value.opposite.point
          (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
          (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) corner.face)
        (by rewrite [parameterOnData_factor common _ _ _ _ rfl rfl];
            exact common.factor_positive (originalIndex sourceSurface.incidence selected corner.face)) common.positive
        ((faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace edge value.opposite
          value.firstChildren value.secondChildren corner.face).cornerTurn corner.position) := by
  unfold CommonParameter.corner
  change Lifted.transport ((value.commonParameter common).maps.get corner.face) _ _
    ((value.bank.get corner.face).cornerTurn corner.position) = _
  let change := parameterAt value common
    (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
    (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) corner.face
  have change_positive : 0 < change.factor := by
    rewrite [parameterAt_factor value common _ _ rfl rfl]
    exact common.factor_positive (originalIndex sourceSurface.incidence selected corner.face)
  have map_eq : (value.commonParameter common).maps.get corner.face = change := by
    unfold commonParameter CommonParameter.ofMaps
    exact DependentVector.ofFn_get _ corner.face
  have transported := Lifted.transport_eq_of_map_eq _ change
    ((value.commonParameter common).factor_positive corner.face) change_positive common.positive
    ((value.bank.get corner.face).cornerTurn corner.position) map_eq
  have face_readback := congrArg
    (fun face => Lifted.transport change change_positive common.positive (face.cornerTurn corner.position))
    (value.face_eq corner.face)
  exact transported.trans (face_readback.trans
    (Face.castData_transport_corner (value.input_eq corner.face).symm _ _ _ _ corner.position))

/-- Each untouched corner evaluates the same original cached lifted turn through its original chart map. -/
theorem commonParameter_oldCorner (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corner : Corner owner)
    (notFirst : corner.face ≠ (sourceSurface.incidence.corner (.interior selected false)).face)
    (notSecond : corner.face ≠ (sourceSurface.incidence.corner (.interior selected true)).face) :
    (value.commonParameter common).corner
        (oldCorner sourceSurface.incidence selected corner notFirst notSecond) = common.corner corner := by
  let target := ofEdge sourceSurface.incidence selected
  let index := oldFace sourceSurface.incidence selected corner.face
  let same := dataAt_oldFace sourceInputs sourceSurface.incidence selected edge.point value.opposite.point
    corner.face notFirst notSecond
  let sourceMap := common.maps.get corner.face
  let change := Pair.ParameterMap.castSource
    (congrArg (fun input => input.form.determinant) same).symm sourceMap
  have change_positive : 0 < change.factor := by
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive corner.face
  have map_eq : parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index = change := by
    apply Pair.ParameterMap.ext
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl,
      originalIndex_oldFace sourceSurface.incidence selected corner.face notFirst notSecond,
      Pair.ParameterMap.castSource_factor]
    rfl
  let retained := Face.reindex target index oldVertex
    (oldFace_readback sourceSurface.incidence selected corner.face notFirst notSecond) (original.bank.get corner.face)
  have face_eq : faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace
      edge value.opposite value.firstChildren value.secondChildren index =
        Face.castData same.symm retained := Face.unique _ _
  have map_positive : 0 < (parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index).factor := by
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl]
    exact common.factor_positive (originalIndex sourceSurface.incidence selected index)
  have map_bridge := Lifted.transport_eq_of_map_eq _ change map_positive change_positive common.positive
    ((faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace edge value.opposite
      value.firstChildren value.secondChildren index).cornerTurn corner.position) map_eq
  have face_bridge := congrArg
    (fun face => Lifted.transport change change_positive common.positive (face.cornerTurn corner.position)) face_eq
  exact (value.commonParameter_corner common
    (oldCorner sourceSurface.incidence selected corner notFirst notSecond)).trans
    (map_bridge.trans (face_bridge.trans
      (Face.castData_transport_corner same.symm retained sourceMap
        (common.factor_positive corner.face) common.positive corner.position)))

/-- Every first-parent child corner consumes its retained child sector through the same original chart map. -/
theorem commonParameter_firstChildCorner (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (half : Fin 2) (corner : Fin 3) :
    (value.commonParameter common).corner
        ⟨childFace sourceSurface.incidence selected (childPosition false half), corner⟩ =
      Lifted.transport (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
        (common.factor_positive (sourceSurface.incidence.corner (.interior selected false)).face) common.positive
        (value.firstChildren.cornerTurn half corner) := by
  let source := sourceSurface.incidence.corner (.interior selected false)
  let target := ofEdge sourceSurface.incidence selected
  let index : Fin (faceCount + 3) := childFace sourceSurface.incidence selected (childPosition false half)
  let same := dataAt_child sourceInputs sourceSurface.incidence selected edge.point value.opposite.point false half
  let sourceMap := common.maps.get source.face
  let change := Pair.ParameterMap.castSource
    (congrArg (fun input => input.form.determinant) same).symm sourceMap
  have changeFactor : change.factor = sourceMap.factor :=
    Pair.ParameterMap.castSource_factor
      (congrArg (fun input => input.form.determinant) same).symm sourceMap
  have change_positive : 0 < change.factor :=
    changeFactor.symm ▸ common.factor_positive source.face
  have map_eq : parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index = change := by
    apply Pair.ParameterMap.ext
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl, originalIndex_child,
      changeFactor]
    rfl
  let child := value.firstChildren.face target index half (faces_parent sourceSurface.incidence selected false half)
  have face_eq : faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace
      edge value.opposite value.firstChildren value.secondChildren index =
        Face.castData same.symm child := Face.unique _ _
  have map_positive : 0 < (parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index).factor := by
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl]
    exact common.factor_positive (originalIndex sourceSurface.incidence selected index)
  have map_bridge := Lifted.transport_eq_of_map_eq _ change map_positive change_positive common.positive
    ((faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace edge value.opposite
      value.firstChildren value.secondChildren index).cornerTurn corner) map_eq
  have face_bridge := congrArg
    (fun face => Lifted.transport change change_positive common.positive (face.cornerTurn corner)) face_eq
  have child_bridge := congrArg (Lifted.transport sourceMap (common.factor_positive source.face) common.positive)
    (value.firstChildren.face_cornerTurn target index half
      (faces_parent sourceSurface.incidence selected false half) corner)
  exact (value.commonParameter_corner common ⟨index, corner⟩).trans
    (map_bridge.trans (face_bridge.trans
      ((Face.castData_transport_corner same.symm child sourceMap
        (common.factor_positive source.face) common.positive corner).trans child_bridge)))

/-- Every second-parent child corner consumes its retained child sector through the same original chart map. -/
theorem commonParameter_secondChildCorner (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (half : Fin 2) (corner : Fin 3) :
    (value.commonParameter common).corner
        ⟨childFace sourceSurface.incidence selected (childPosition true half), corner⟩ =
      Lifted.transport (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face)
        (common.factor_positive (sourceSurface.incidence.corner (.interior selected true)).face) common.positive
        (value.secondChildren.cornerTurn half corner) := by
  let source := sourceSurface.incidence.corner (.interior selected true)
  let target := ofEdge sourceSurface.incidence selected
  let index : Fin (faceCount + 3) := childFace sourceSurface.incidence selected (childPosition true half)
  let same := dataAt_child sourceInputs sourceSurface.incidence selected edge.point value.opposite.point true half
  let sourceMap := common.maps.get source.face
  let change := Pair.ParameterMap.castSource
    (congrArg (fun input => input.form.determinant) same).symm sourceMap
  have changeFactor : change.factor = sourceMap.factor :=
    Pair.ParameterMap.castSource_factor
      (congrArg (fun input => input.form.determinant) same).symm sourceMap
  have change_positive : 0 < change.factor :=
    changeFactor.symm ▸ common.factor_positive source.face
  have map_eq : parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index = change := by
    apply Pair.ParameterMap.ext
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl, originalIndex_child,
      changeFactor]
    rfl
  let child := value.secondChildren.face target index half (faces_parent sourceSurface.incidence selected true half)
  have face_eq : faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace
      edge value.opposite value.firstChildren value.secondChildren index =
        Face.castData same.symm child := Face.unique _ _
  have map_positive : 0 < (parameterOnData common edge.point value.opposite.point
      (common.maps.get (sourceSurface.incidence.corner (.interior selected false)).face)
      (common.maps.get (sourceSurface.incidence.corner (.interior selected true)).face) index).factor := by
    rewrite [parameterOnData_factor common _ _ _ _ rfl rfl]
    exact common.factor_positive (originalIndex sourceSurface.incidence selected index)
  have map_bridge := Lifted.transport_eq_of_map_eq _ change map_positive change_positive common.positive
    ((faceAt original.bank sourceSurface.incidence selected value.firstFace value.secondFace edge value.opposite
      value.firstChildren value.secondChildren index).cornerTurn corner) map_eq
  have face_bridge := congrArg
    (fun face => Lifted.transport change change_positive common.positive (face.cornerTurn corner)) face_eq
  have child_bridge := congrArg (Lifted.transport sourceMap (common.factor_positive source.face) common.positive)
    (value.secondChildren.face_cornerTurn target index half
      (faces_parent sourceSurface.incidence selected true half) corner)
  exact (value.commonParameter_corner common ⟨index, corner⟩).trans
    (map_bridge.trans (face_bridge.trans
      ((Face.castData_transport_corner same.symm child sourceMap
        (common.factor_positive source.face) common.positive corner).trans child_bridge)))

/-- Each unchanged endpoint in a selected original parent preserves its exact complete original lifted corner. -/
private theorem commonParameter_endpoint_in_parent
    (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (parent : Bool) (corner : Corner owner)
    (sameFace : corner.face = (sourceSurface.incidence.corner (.interior selected parent)).face)
    (different : corner ≠ (sourceSurface.incidence.corner (.interior selected parent)).previous) :
    (value.commonParameter common).corner (edgeCorner sourceSurface.incidence selected corner) =
      common.corner corner := by
  cases parent
  · let source := sourceSurface.incidence.corner (.interior selected false)
    rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
    · have same : corner = source := Corner.ext sameFace atSource
      rewrite [same, edgeCorner_source, value.commonParameter_firstChildCorner,
        value.firstChildren.first_corner, value.firstFace_eq]
      rfl
    · have same : corner = source.next := Corner.ext sameFace atNext
      rewrite [same, edgeCorner_next, value.commonParameter_firstChildCorner,
        value.firstChildren.second_corner, value.firstFace_eq]
      rfl
    · exact False.elim (different (Corner.ext sameFace atPrevious))
  · let source := sourceSurface.incidence.corner (.interior selected true)
    rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
    · have same : corner = source := Corner.ext sameFace atSource
      rewrite [same, edgeCorner_source, value.commonParameter_secondChildCorner,
        value.secondChildren.first_corner, value.secondFace_eq]
      rfl
    · have same : corner = source.next := Corner.ext sameFace atNext
      rewrite [same, edgeCorner_next, value.commonParameter_secondChildCorner,
        value.secondChildren.second_corner, value.secondFace_eq]
      rfl
    · exact False.elim (different (Corner.ext sameFace atPrevious))

/-- Every original endpoint or untouched corner preserves its same complete lift after interior splitting. -/
theorem commonParameter_endpoint (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corner : Corner owner)
    (different : ∀ parent, corner ≠ (sourceSurface.incidence.corner (.interior selected parent)).previous) :
    (value.commonParameter common).corner (edgeCorner sourceSurface.incidence selected corner) =
      common.corner corner := by
  by_cases first : corner.face = (sourceSurface.incidence.corner (.interior selected false)).face
  · exact commonParameter_endpoint_in_parent value common false corner first (different false)
  · by_cases second : corner.face = (sourceSurface.incidence.corner (.interior selected true)).face
    · exact commonParameter_endpoint_in_parent value common true corner second (different true)
    · rewrite [edgeCorner_unchanged sourceSurface.incidence selected corner first second]
      exact value.commonParameter_oldCorner common corner first second

/-- Both actual refined opposite-corner sectors preserve the same complete lifted original corner. -/
theorem commonParameter_oppositeFiber (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (parent : Bool) :
    Lifted.sum common.positive (value.commonParameter common).corner
        [⟨childFace sourceSurface.incidence selected (childPosition parent 1), 2⟩,
          ⟨childFace sourceSurface.incidence selected (childPosition parent 0), 2⟩] =
      common.corner (sourceSurface.incidence.corner (.interior selected parent)).previous := by
  cases parent
  · dsimp only [Lifted.sum]
    rewrite [Lifted.compose_zero, value.commonParameter_firstChildCorner, value.commonParameter_firstChildCorner,
      Lifted.compose_comm, ← Lifted.transport_compose, value.firstChildren.opposite_corner, value.firstFace_eq]
    rfl
  · dsimp only [Lifted.sum]
    rewrite [Lifted.compose_zero, value.commonParameter_secondChildCorner, value.commonParameter_secondChildCorner,
      Lifted.compose_comm, ← Lifted.transport_compose, value.secondChildren.opposite_corner, value.secondFace_eq]
    rfl

/-- Each ordered original-corner refinement preserves its same actual lift and all integer carries. -/
theorem commonParameter_cornerFiber (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corner : Corner owner) :
    Lifted.sum common.positive (value.commonParameter common).corner
        (cornerFiber sourceSurface.incidence selected corner) = common.corner corner := by
  dsimp only [cornerFiber]
  split
  · rename_i splitCorner
    rcases splitCorner with first | second
    · rewrite [first, firstCorner_previous_source, edgeCorner_previous]
      exact value.commonParameter_oppositeFiber common false
    · rewrite [second, firstCorner_previous_source, edgeCorner_previous]
      exact value.commonParameter_oppositeFiber common true
  · rename_i unchanged
    rewrite [Lifted.sum_singleton]
    apply value.commonParameter_endpoint common corner
    intro parent
    cases parent
    · exact fun same => unchanged (.inl same)
    · exact fun same => unchanged (.inr same)

/-- Refining any ordered original corner word preserves its complete finite lifted sum. -/
theorem commonParameter_cornerWord (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corners : List (Corner owner)) :
    Lifted.sum common.positive (value.commonParameter common).corner
        (corners.flatMap (cornerFiber sourceSurface.incidence selected)) =
      Lifted.sum common.positive common.corner corners :=
  (Lifted.sum_flatMap common.positive (value.commonParameter common).corner
    (cornerFiber sourceSurface.incidence selected) corners).trans
    (Lifted.sum_congr common.positive corners _ common.corner
      (fun corner _ => value.commonParameter_cornerFiber common corner))

/-- The actual new-point sectors in either original parent evaluate to the same lifted half turn. -/
theorem commonParameter_newParentStar (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (parent : Bool) :
    Lifted.sum common.positive (value.commonParameter common).corner
        [⟨childFace sourceSurface.incidence selected (childPosition parent 0), 1⟩,
          ⟨childFace sourceSurface.incidence selected (childPosition parent 1), 0⟩] =
      Lifted.halfTurn common.positive := by
  cases parent
  · dsimp only [Lifted.sum]
    rewrite [Lifted.compose_zero, value.commonParameter_firstChildCorner, value.commonParameter_firstChildCorner,
      ← Lifted.transport_compose, value.firstChildren.boundary_sum, Lifted.transport_halfTurn]
    rfl
  · dsimp only [Lifted.sum]
    rewrite [Lifted.compose_zero, value.commonParameter_secondChildCorner, value.commonParameter_secondChildCorner,
      ← Lifted.transport_compose, value.secondChildren.boundary_sum, Lifted.transport_halfTurn]
    rfl

/-- The actual new interior cycle evaluates its four retained sectors to one complete lifted full turn. -/
theorem commonParameter_newOrder (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) :
    Lifted.sum common.positive (value.commonParameter common).corner
        (newOrder sourceSurface.incidence selected).corners = Lifted.fullTurn common.positive := by
  have corners : (newOrder sourceSurface.incidence selected).corners =
      [radialCorner sourceSurface.incidence selected false false,
        halfCorner sourceSurface.incidence selected 1 false] ++
      [radialCorner sourceSurface.incidence selected true false,
        halfCorner sourceSurface.incidence selected 0 true] := rfl
  rewrite [corners, Lifted.sum_append]
  exact congrArg₂ Lifted.compose (value.commonParameter_newParentStar common false)
    (value.commonParameter_newParentStar common true) |>.trans
    (Lifted.halfTurn_compose common.positive)

/-- Every original vertex preserves its same actual defect or boundary turning after interior edge splitting. -/
theorem commonParameter_oldVertex (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (vertex : Fin vertexCount) :
    (Expression.vertexContribution (realization := (value.realization original).bank)
      (orders := orders sourceSurface.incidence sourceOrders selected) (oldVertex vertex)).evaluate
        (value.commonParameter common) =
      (Expression.vertexContribution (realization := original.bank)
        (orders := sourceOrders) vertex).evaluate common := by
  have weight : Expression.unitWeight
      (orders := orders sourceSurface.incidence sourceOrders selected) (oldVertex vertex) =
      Expression.unitWeight (orders := sourceOrders) vertex := by
    unfold Expression.unitWeight
    rewrite [orders_oldVertex]
    rfl
  have sectors := (congrArg
    (fun order => Lifted.sum common.positive (value.commonParameter common).corner order.corners)
    (orders_oldVertex sourceSurface.incidence sourceOrders selected vertex)).trans
      (value.commonParameter_cornerWord common (sourceOrders vertex).corners)
  exact (Expression.evaluate_vertexContribution (orders := orders sourceSurface.incidence sourceOrders selected)
    (value.commonParameter common) (oldVertex vertex)).trans
    ((congrArg₂ Lifted.compose
      (congrArg (Lifted.multiple (Lifted.halfTurn common.positive)) weight)
      (congrArg Lifted.inverse sectors)).trans
        (Expression.evaluate_vertexContribution (orders := sourceOrders) common vertex).symm)

/-- The appended interior vertex has exactly zero actual defect in the same original common parameter. -/
theorem commonParameter_newVertex (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) :
    (Expression.vertexContribution (realization := (value.realization original).bank)
      (orders := orders sourceSurface.incidence sourceOrders selected) (newVertex vertexCount)).evaluate
        (value.commonParameter common) = Lifted.zero common.positive := by
  have weight : Expression.unitWeight
      (orders := orders sourceSurface.incidence sourceOrders selected) (newVertex vertexCount) = 2 := by
    unfold Expression.unitWeight
    rewrite [orders_newVertex]
    rfl
  have ordered := commonParameter_newOrder value common
  have orderCorners := congrArg Surface.Triangulation.LinkOrder.corners
    (orders_newVertex sourceSurface.incidence sourceOrders selected)
  have sectors := Eq.mpr
    (congrArg (fun corners : List (Corner (ofEdge sourceSurface.incidence selected)) =>
      Lifted.sum common.positive (value.commonParameter common).corner corners =
        Lifted.fullTurn common.positive) orderCorners) ordered
  have double : Lifted.multiple (Lifted.halfTurn common.positive) 2 = Lifted.fullTurn common.positive := by
    change Lifted.compose (Lifted.compose (Lifted.zero common.positive) (Lifted.halfTurn common.positive))
      (Lifted.halfTurn common.positive) = _
    rewrite [Lifted.zero_compose]
    exact Lifted.halfTurn_compose common.positive
  exact (Expression.evaluate_vertexContribution (orders := orders sourceSurface.incidence sourceOrders selected)
    (value.commonParameter common) (newVertex vertexCount)).trans
    ((congrArg₂ Lifted.compose
      ((congrArg (Lifted.multiple (Lifted.halfTurn common.positive)) weight).trans double)
      (congrArg Lifted.inverse sectors)).trans (Lifted.compose_inverse _))

/-- Both actual half-cell orientations consume their same original parent common-map factor. -/
theorem commonParameter_halfCorner_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (half : Fin 2) (reversed : Bool) :
    ((value.commonParameter common).maps.get (halfCorner sourceSurface.incidence selected half reversed).face).factor =
      (common.maps.get (sourceSurface.incidence.corner (.interior selected reversed)).face).factor := by
  rewrite [value.commonParameter_factor, originalIndex_halfCorner]
  rfl

/-- Each outgoing occurrence in a selected original parent reads that exact same original face index. -/
private theorem originalIndex_in_parent (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) (corner : Corner owner)
    (sameFace : corner.face = (checked.corner (.interior selected parent)).face) :
    originalIndex checked selected (edgeCorner checked selected corner).face = corner.face := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
  · have same : corner = source := Corner.ext sameFace atSource
    rewrite [same, edgeCorner_source, originalIndex_child]
    rfl
  · have same : corner = source.next := Corner.ext sameFace atNext
    rewrite [same, edgeCorner_next, originalIndex_child]
    rfl
  · have same : corner = source.previous := Corner.ext sameFace atPrevious
    rewrite [same, edgeCorner_previous, originalIndex_child]
    rfl

/-- Every actual retained outgoing corner reads its exact unchanged original face parent index. -/
theorem originalIndex_edgeCorner (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (corner : Corner owner) :
    originalIndex checked selected (edgeCorner checked selected corner).face = corner.face := by
  by_cases first : corner.face = (checked.corner (.interior selected false)).face
  · exact originalIndex_in_parent checked selected false corner first
  · by_cases second : corner.face = (checked.corner (.interior selected true)).face
    · exact originalIndex_in_parent checked selected true corner second
    · rewrite [edgeCorner_unchanged checked selected corner first second]
      exact originalIndex_oldFace checked selected corner.face first second

/-- Every actual original outgoing occurrence consumes its same original common-map factor. -/
theorem commonParameter_edgeCorner_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (corner : Corner owner) :
    ((value.commonParameter common).maps.get (edgeCorner sourceSurface.incidence selected corner).face).factor =
      (common.maps.get corner.face).factor := by
  rewrite [value.commonParameter_factor, originalIndex_edgeCorner]
  rfl

/-- Each actual retained old cell consumes its same original common-map factor through the original corner parent. -/
theorem commonParameter_oldInternal_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter)
    (index : Fin owner.internalEdges.length) (different : index ≠ selected) (reversed : Bool) :
    let target := (manifold sourceSurface selected).incidence.corner
      (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)
    let parent := sourceSurface.incidence.corner (.interior index reversed)
    ((value.commonParameter common).maps.get target.face).factor = (common.maps.get parent.face).factor := by
  dsimp only
  change ((value.commonParameter common).maps.get ((incidence sourceSurface.incidence selected).corner
    (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)).face).factor = _
  rewrite [incidence_oldInternal sourceSurface.incidence selected index different reversed]
  exact value.commonParameter_edgeCorner_factor common _

/-- Both actual radial occurrences read their same unchanged original parent face index. -/
theorem originalIndex_radialCorner (checked : Surface.Triangulation.Incidence sourceGluing)
  (selected : Fin owner.internalEdges.length)
    (parent : Bool) (reversed : Bool) : originalIndex checked selected (radialCorner checked
      selected parent reversed).face = (checked.corner (.interior selected parent)).face := by
  cases reversed
  · change originalIndex checked selected (childFace checked selected (childPosition parent 0)) = _
    exact originalIndex_child checked selected parent 0
  · change originalIndex checked selected (childFace checked selected (childPosition parent 1)) = _
    exact originalIndex_child checked selected parent 1

/-- Every actual incoming interior-refined occurrence keeps the same original corner's face parent. -/
theorem originalIndex_firstCorner (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (corner : Corner owner) :
    originalIndex checked selected (firstCorner checked selected corner).face = corner.face := by
  dsimp only [firstCorner]
  split
  · rename_i same
    exact (originalIndex_radialCorner checked selected false true).trans (congrArg Corner.face same).symm
  · split
    · rename_i same
      exact (originalIndex_radialCorner checked selected true true).trans (congrArg Corner.face same).symm
    · exact originalIndex_edgeCorner checked selected corner

/-- Every occurrence in an original corner's actual ordered refinement fiber keeps that original face parent. -/
theorem originalIndex_fiber (checked : Surface.Triangulation.Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length)
    (corner : Corner owner) (occurrence : Corner (ofEdge checked selected))
    (member : occurrence ∈ cornerFiber checked selected corner) :
    originalIndex checked selected occurrence.face = corner.face := by
  dsimp only [cornerFiber] at member
  split at member
  · cases member with
    | head => exact originalIndex_firstCorner checked selected corner
    | tail _ retained =>
        cases retained with
        | head => exact originalIndex_edgeCorner checked selected corner
        | tail _ impossible => cases impossible
  · cases member with
    | head => exact originalIndex_edgeCorner checked selected corner
    | tail _ impossible => cases impossible

/-- Both actual radial occurrences execute their same original parent common-map factor. -/
theorem commonParameter_radialCorner_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (parent : Bool) (reversed : Bool) :
    ((value.commonParameter common).maps.get (radialCorner sourceSurface.incidence selected parent
      reversed).face).factor =
      (common.maps.get (sourceSurface.incidence.corner (.interior selected parent)).face).factor := by
  rewrite [value.commonParameter_factor, originalIndex_radialCorner]
  rfl

/-- Both actual radial cell lookups consume their same original parent common-map factor. -/
theorem commonParameter_radial_factor (value : Interior original.bank sourceSurface.incidence selected edge)
    (common : CommonParameter original.bank parameter) (parent : Bool) (reversed : Bool) :
    let target := (manifold sourceSurface selected).incidence.corner
      (.interior (radialIndex sourceSurface.incidence selected parent) reversed)
    ((value.commonParameter common).maps.get target.face).factor = (common.maps.get
      (sourceSurface.incidence.corner (.interior selected parent)).face).factor := by
  dsimp only
  change ((value.commonParameter common).maps.get ((incidence sourceSurface.incidence selected).corner
    (.interior (radialIndex sourceSurface.incidence selected parent) reversed)).face).factor = _
  rewrite [incidence_radial sourceSurface.incidence selected parent reversed]
  exact value.commonParameter_radialCorner_factor common parent reversed

end Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior
