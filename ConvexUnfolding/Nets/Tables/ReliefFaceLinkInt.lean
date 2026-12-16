module
public import ConvexUnfolding.Nets.Tables.ReliefFaceClasses
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer-coordinate identity for the shared face responses
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def chartCornerInt (v : Nat) :=
  footprintI (sheetOf v) (SectionI.HGT.corner (lk 64 CF (0,0,0) (faceOf v)) (cornerOf v))

theorem cornerInt_point (v : Nat) : scaledPoint latticeDen (chartCornerInt v)=pointOf v := by
  simp only [chartCornerInt,lkF,pointOf,label,placedPoint]

def integerFaceLink (i : Nat) :=
  let j := faceClass i
  let r := faceRepresentative j
  let a := faceCorner i
  let b := faceCorner r
  decide (j<faceClassCount ∧ faceRoot i=faceRoot r ∧ facePoint i=facePoint r ∧
    faceVector i=faceVector r ∧ packed slopeCode 7 (a/3)=packed slopeCode 7 (b/3) ∧
    packed potentialCode 7 (a/3)=packed potentialCode 7 (b/3) ∧
    chartCornerInt a=chartCornerInt (pointRep (facePoint i)))

theorem link_of_integer (i : Nat) (h : integerFaceLink i=true) : faceLink i=true := by
  obtain ⟨hj,hr,hp,hv,hs,hg,hx⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨hj,hr,hp,hv,hs,hg,?_⟩
  exact (cornerInt_point _).symm.trans ((congrArg (scaledPoint latticeDen) hx).trans (cornerInt_point _))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
