module

public import ConvexUnfolding.Nets.Tables.ReliefContactEntries
public import ConvexUnfolding.Nets.Tables.ReliefWindingRecordSound
public import ConvexUnfolding.Nets.Tables.ReliefAngleSupport
public import ConvexUnfolding.Nets.Tables.ReliefContactKeyDecode

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An indexed equivalence test preserves the exact integer and rational records
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def contactDirection (e : Nat) := normalized (edgeDirection e (cornerOf e))

def contactRecord (a b e c : Nat) :=
  numberRecord (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) 0 (pointOf a) (contactDirection e)

def contactRecordValue (a b e c : Nat) (k : Nat → Int) :=
  recordValue (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) 0 (pointOf a) (contactDirection e) k

theorem direction_from_check (v : Nat) (hv : validFace v=true) (hd : directionTest v=true) :
    contactDirection v=canonicalAxis (dirOf v) := by
  simpa only [directionTest,hv,Bool.not_true,Bool.false_or,decide_eq_true_eq,contactDirection] using hd

theorem point_from_slot (v : Nat) (hw : label (faceOf v) (cornerOf v)<901)
    (hv : slotValid (sheetOf v) (label (faceOf v) (cornerOf v))=true)
    (hc : slotCheck (sheetOf v*901+label (faceOf v) (cornerOf v))=true) :
    pointOf v=scaledPoint latticeDen (rankPoint (rankOf v)) := by
  have h := (rank_of_checked_slot (sheetOf v) _ hw hv hc).2
  exact congrArg (scaledPoint latticeDen) h.symm

private def sameChart (a b : Nat) : Prop :=
  sheetOf a=sheetOf b ∧ packed potentialCode 7 (a/3)=packed potentialCode 7 (b/3) ∧
    packed slopeCode 7 (a/3)=packed slopeCode 7 (b/3)

private theorem equivalent_fields (a b e c i : Nat) (he : equivalent a b e c i=true) :
    (i<caseCount ∧ c=entryC i ∧ rankOf a=rankOf (entryA i) ∧ dirOf e=dirOf (entryE i)) ∧
     sameChart a (entryA i) ∧ sameChart b (entryB i) := by
  simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

private theorem chart_at_point (a A : Nat) (h : sameChart a A) (c t : Nat) (p : Q2) :
    atPoint (sheetOf a) (faceOf a) c t p=atPoint (sheetOf A) (faceOf A) c t p := by
  have addr (v : Nat) : 1797*sheetOf v+faceOf v=v/3 := by unfold sheetOf faceOf; omega
  dsimp only [atPoint,potential,slope]
  rw [addr a,addr A,h.2.1,h.2.2]

private theorem chart_projection (a A b B : Nat) (hA : sameChart a A) (hB : sameChart b B)
    (c d : Nat) (p axis : Q2) :
    baseProjection (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) d p axis=
      baseProjection (sheetOf A) (faceOf A) c (sheetOf B) (faceOf B) d p axis := by
  unfold baseProjection
  apply congrArg projected
  funext t
  rw [chart_at_point a A hA c t p,chart_at_point b B hB d t p]

theorem record_equiv (a b e c i : Nat) (he : equivalent a b e c i=true)
    (hp : pointOf a=pointOf (entryA i))
    (hdir : contactDirection e=canonicalAxis (dirOf e))
    (hentry : contactDirection (entryE i)=canonicalAxis (dirOf (entryE i))) :
    contactRecord a b e c=contactRecord (entryA i) (entryB i) (entryE i) (entryC i) ∧
      ∀ k, contactRecordValue a b e c k=contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) k := by
  obtain ⟨⟨_,hc,_,hd⟩,hA,hB⟩ := equivalent_fields a b e c i he
  have hax : contactDirection e=contactDirection (entryE i) := hdir.trans ((congrArg canonicalAxis hd).trans hentry.symm)
  have ht : termsOn (sheetOf a) (sheetOf b)=termsOn (sheetOf (entryA i)) (sheetOf (entryB i)) := by rw [hA.1,hB.1]
  have hb := chart_projection a (entryA i) b (entryB i) hA hB (entryC i) 0 (pointOf (entryA i)) (contactDirection (entryE i))
  constructor
  · simp only [contactRecord,numberRecord,hc,hp,hax,ht,hb]
  · intro k
    simp only [contactRecordValue,recordValue,hc,hp,hax,ht,hb]

theorem record_equiv_of_rank (a b e c i : Nat) (he : equivalent a b e c i=true)
    (hp : pointOf a=scaledPoint latticeDen (rankPoint (rankOf a)))
    (hA : pointOf (entryA i)=scaledPoint latticeDen (rankPoint (rankOf (entryA i))))
    (hdir : contactDirection e=canonicalAxis (dirOf e))
    (hentry : contactDirection (entryE i)=canonicalAxis (dirOf (entryE i))) :
    contactRecord a b e c=contactRecord (entryA i) (entryB i) (entryE i) (entryC i) ∧
      ∀ k, contactRecordValue a b e c k=contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) k := by
  have hr := (equivalent_fields a b e c i he).1.2.2.1
  exact record_equiv a b e c i he (hp.trans ((congrArg (fun q => scaledPoint latticeDen (rankPoint q)) hr).trans hA.symm)) hdir hentry

theorem carrier_direction (a b : Nat) (first : Bool) (k : Nat) (hk : k<3) :
    contactDirection (carrier a b first k)=normalized (caseAxis a b first k) := by
  let v := if first then a else b
  have hd : (carrier a b first k)/3=v/3 := by unfold carrier; change (3*(v/3)+k)/3=v/3; omega
  have hm : cornerOf (carrier a b first k)=k := by unfold cornerOf carrier; omega
  simp only [contactDirection,caseAxis,hm,edgeDirection,trianglePoint,sheetOf,faceOf,hd,v]

theorem casePass_of_carrier (a b : Nat) (first : Bool) (k c i : Nat) (hk : k<3)
    (hc : contactRecord a b (carrier a b first k) c=contactRecord (entryA i) (entryB i) (entryE i) (entryC i)) :
    casePass a b first k c 0=passes (sheetOf (entryA i)) (faceOf (entryA i)) (entryC i)
      (sheetOf (entryB i)) (faceOf (entryB i)) 0 (pointOf (entryA i)) (contactDirection (entryE i)) := by
  let checked := fun r : Nat × (Int × Int) × List WindingGap.Generator =>
    WindingGap.compressedCheck r.2.2 r.2.1 ((r.1/2^900:Nat):Int)
  have he := congrArg checked hc
  simpa only [casePass,passes,contactRecord,carrier_direction a b first k hk,checked] using he

end ConvexUnfolding.SectionK.ReliefPackets.Winding

#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.record_equiv
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.record_equiv_of_rank
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.casePass_of_carrier
