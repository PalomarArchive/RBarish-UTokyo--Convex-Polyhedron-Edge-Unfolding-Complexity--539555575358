module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalStored

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Stored face and turn velocity checks through the literal trees

Twins of `storedRepFace` and `storedTurn`. Each check is written as a function `…G` of its record
table lookups, equal to the original by definition, and the twin applies it to the tree lookups
of `ReliefLookupRecordFast` and `ReliefLookupRecordMore`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def storedRepFaceG (faceRep faceCorner faceRoot faceVector facePoint pointRep : Nat → Nat)
    (chartCornerInt : Nat → Int × Int) (j : Nat) : Bool :=
  let r := faceRep j
  let a := faceCorner r
  let m := faceShape j
  let k := shapeTag m
  let codes := HingeIntegral.affineCodes (a/3)
  decide (m<141 ∧ k=(codes.1,codes.2,faceRoot r) ∧
    evalAffine (affineValue m) (scaledPoint latticeDen (chartCornerInt a))=readVelocity G (fastVelocityZ (faceVector r)) ∧
    chartCornerInt a=chartCornerInt (pointRep (facePoint r)))

theorem storedRepFace_G : storedRepFace = storedRepFaceG faceRepresentative faceCorner faceRoot faceVector
    facePoint pointRep chartCornerInt := rfl

def storedTurnG (turnId turnPoint turnVector pointRep : Nat → Nat) (chartCornerInt : Nat → Int × Int)
    (i : Nat) : Bool :=
  let n := turnId i
  decide (n<29 ∧ evalAffine (affineValue (141+n)) (scaledPoint latticeDen (chartCornerInt (pointRep (turnPoint i))))=
    readVelocity G (fastVelocityZ (turnVector i)))

theorem storedTurn_G : storedTurn = storedTurnG turnId turnPoint turnVector pointRep chartCornerInt := rfl

def storedRepFaceF := storedRepFaceG faceRepF faceCornerF faceRootF faceVectorF facePointF pointRepF
  chartCornerIntF
def storedTurnF := storedTurnG turnIdF turnPointF turnVectorF pointRepF chartCornerIntF

theorem storedRepFaceF_eq : storedRepFaceF = storedRepFace := by
  rw [storedRepFace_G]; unfold storedRepFaceF
  rw [faceRepF_eq, faceCornerF_eq, faceRootF_eq, faceVectorF_eq, facePointF_eq, pointRepF_eq,
    chartCornerIntF_eq]

theorem storedTurnF_eq : storedTurnF = storedTurn := by
  rw [storedTurn_G]; unfold storedTurnF
  rw [turnIdF_eq, turnPointF_eq, turnVectorF_eq, pointRepF_eq, chartCornerIntF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
