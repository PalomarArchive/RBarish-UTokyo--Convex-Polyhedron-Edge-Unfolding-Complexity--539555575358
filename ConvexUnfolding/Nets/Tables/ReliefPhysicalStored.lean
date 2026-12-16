module
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocity
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShapes
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegralBinding
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Physical velocity checks using the validated integer projection lookup
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def storedRepFace (j : Nat) : Bool :=
  let r := faceRepresentative j
  let a := faceCorner r
  let m := faceShape j
  let k := shapeTag m
  let codes := HingeIntegral.affineCodes (a/3)
  decide (m<141 ∧ k=(codes.1,codes.2,faceRoot r) ∧
    evalAffine (affineValue m) (scaledPoint latticeDen (chartCornerInt a))=readVelocity G (fastVelocityZ (faceVector r)) ∧
    chartCornerInt a=chartCornerInt (pointRep (facePoint r)))
def storedTurn (i : Nat) : Bool :=
  let n := turnId i
  decide (n<29 ∧ evalAffine (affineValue (141+n)) (scaledPoint latticeDen (chartCornerInt (pointRep (turnPoint i))))=
    readVelocity G (fastVelocityZ (turnVector i)))


theorem stored_face_range (a n : Nat) (h : (List.range' a n).all storedRepFace=true) :
    (List.range' a n).all repFaceCheck=true := by
  have eq : storedRepFace=fastRepFace := funext fun i => by
    simp only [storedRepFace,fastRepFace,fastVelocityZ_eq]
  exact physical_face_range a n (eq ▸ h)

theorem stored_turn_range (a n : Nat) (h : (List.range' a n).all storedTurn=true) :
    (List.range' a n).all checkTurn=true := by
  have eq : storedTurn=fastTurn := funext fun i => by
    simp only [storedTurn,fastTurn,fastVelocityZ_eq]
  exact physical_turn_range a n (eq ▸ h)

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
