module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffine
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transport from projected affine data to the registered physical slot checks
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid
set_option maxRecDepth 16000
private theorem physical_component (p : Q2)
    (u v w h : Nat → Rat) (hyp : ∀ b, h b=u b+p.1*v b+p.2*w b) :
    projected h=add2 (add2 (projected u) (scale2 p.1 (projected v))) (scale2 p.2 (projected w)) := by
  rw [projected_congr h (fun b => u b+p.1*v b+p.2*w b) (fun b _ => hyp b)]
  rw [projected_add,projected_add,projected_scale,projected_scale]

theorem vector_rigid (g : Nat → Q2) (k : Nat → Rat × Q2) (p : Q2) :
    vector (fun b => rigidAt (g b) (k b) p)=evalAffine (makeAffine g k) p := by
  apply Prod.ext
  all_goals
    dsimp only [vector,makeAffine,evalAffine]
    apply physical_component p
    intro b
    dsimp only [rigidAt,HGT.strain,HGT.killing,add2,scale2,dot2,J2]
    simp only [Rat.div_def]
    grind

theorem fastFace_sound (valid : ∀ m, m<170 → validAffine m=true) (j : Nat) (ok : fastRepFace j=true) :
    repFaceCheck j=true := by
  let r := faceRepresentative j
  let a := faceCorner r
  let m := faceShape j
  obtain ⟨hm,hk,hv,hp⟩ := of_decide_eq_true ok
  change m<141 at hm
  change shapeTag m=(_,_,faceRoot r) at hk
  change evalAffine (affineValue m) (scaledPoint latticeDen (chartCornerInt a))=_ at hv
  have addr : 1797*sheetOf a+faceOf a=a/3 := by unfold sheetOf faceOf; omega
  have hh : actualAffine m=affineValue m := of_decide_eq_true (valid m (by omega))
  rw [←hh,actualAffine,if_pos hm,hk,HingeIntegral.affineCodes_eq,cornerInt_point] at hv
  apply decide_eq_true
  refine ⟨?_,(cornerInt_point _).symm.trans ((congrArg (scaledPoint latticeDen) hp).trans (cornerInt_point _))⟩
  change face a (faceRoot r)=_
  unfold face atPoint
  rw [vector_rigid]
  have hs : slope (sheetOf a) (faceOf a)=shapeGrad (packed slopeCode 7 (a/3)) := by
    funext b
    simp only [shapeGrad,slope,addr]
  have ht : (fun b => addTriple (subTriple (rootField (faceRoot r) b) (potential 6 (rootId (faceRoot r)) b))
        (potential (sheetOf a) (faceOf a) b))=shapeShift (packed potentialCode 7 (a/3)) (faceRoot r) := by
    funext b
    simp only [shapeShift,potential,addr]
  rw [hs,ht]
  exact hv

theorem fastTurn_sound (valid : ∀ m, m<170 → validAffine m=true) (i : Nat) (ok : fastTurn i=true) :
    checkTurn i=true := by
  obtain ⟨hn,hv⟩ := of_decide_eq_true ok
  have HH := of_decide_eq_true (valid (141+turnId i) (by omega))
  change actualAffine (141+turnId i)=_ at HH
  rw [←HH,actualAffine,if_neg (by omega),Nat.add_sub_cancel_left,cornerInt_point,←vector_rigid] at hv
  apply decide_eq_true
  simpa only [turn,rigidAt,HGT.strain,scale2,dot2,add2,Rat.zero_mul,Rat.zero_add,Rat.div_def,Rat.mul_zero] using hv

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
