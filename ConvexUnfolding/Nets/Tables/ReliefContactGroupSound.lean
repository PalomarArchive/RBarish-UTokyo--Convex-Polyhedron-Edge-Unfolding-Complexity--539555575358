module
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedProof

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A supporting edge uses the representative stored with its two face classes
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

private theorem group_link_fields (s a b : Nat) (h : groupLink s a b=true) :
    s<groupCount ∧ groupOwner s=a ∧ groupOther s=faceStamp b := by
  simp only [groupLink,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  unfold groupOwner groupOther
  omega

private theorem hit_of_axes (a b s : Nat) (first : Bool) (c k : Nat) (hk : k<3)
    (h : groupAxis a b s first c=true) (hf : quickCaseSupported a b first k=true)
    (hz : groupHorizontal a b (carrier a b first k)=false) : maskHit s first k c=true := by
  rcases Bool.or_eq_true_iff.mp h with all|some
  · have ht := beq_iff_eq.mp all
    unfold maskHit
    rw [ht]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide
  · have ht := List.all_eq_true.mp some k (List.mem_range.mpr hk)
    simpa only [maskHit,hf,hz,Bool.not_true,Bool.or_false] using ht

private theorem certified_group_slot (s : Nat) (first : Bool) (c k : Nat)
    (hc : c=1 ∨ c=2) (hk : k<3) (h : groupCheck s=true) (hit : maskHit s first k c=true) :
    candidateSlot s first k c<caseCount ∧
    taggedGroup s first k c=wordTag (candidateSlot s first k c) := by
  have t1 := List.all_eq_true.mp h c (by rcases hc with rfl|rfl <;> simp)
  have t2 := List.all_eq_true.mp t1 first (by cases first <;> simp)
  have t3 := List.all_eq_true.mp t2 k (List.mem_range.mpr hk)
  simpa only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using t3

theorem group_witness (checked : ∀ s : Nat, s<groupCount → groupCheck s=true)
    (a b : Nat) (first : Bool) (c k : Nat) (hc : c=1 ∨ c=2) (hk : k<3)
    (hpair : groupPair a b=true) (hd : (a/3==b/3)=false)
    (hs : (sheetOf a != 6 && sheetOf a==sheetOf b)=false)
    (ha : rootCompatible a c=true) (hb : rootCompatible b 0=true)
    (hf : quickCaseSupported a b first k=true) (hz : groupHorizontal a b (carrier a b first k)=false) :
    ∃ i, i<caseCount ∧ fastKey a b (carrier a b first k) c=wordTag i := by
  let s := groupFor a b
  let t := groupFor b a
  simp only [groupPair,hd,hs,hb,Bool.not_true,Bool.false_or,Bool.or_false,Bool.and_eq_true] at hpair
  obtain ⟨⟨ls,lt⟩,hh⟩ := hpair
  have pair := List.all_eq_true.mp hh c (by rcases hc with rfl|rfl <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or,Bool.and_eq_true] at pair
  cases first with
  | true =>
    have h := group_link_fields s a b ls
    have hit := hit_of_axes a b s true c k hk pair.1 hf hz
    obtain ⟨bound,eq⟩ := certified_group_slot s true c k hc hk (checked s h.1) hit
    refine ⟨_,bound,?_⟩
    simpa only [taggedGroup,groupKey,fastKey,carrier,h.2.1,h.2.2,quickDir_eq,ite_true] using eq
  | false =>
    have h := group_link_fields t b a lt
    have hit := hit_of_axes a b t false c k hk pair.2 hf hz
    obtain ⟨bound,eq⟩ := certified_group_slot t false c k hc hk (checked t h.1) hit
    refine ⟨_,bound,?_⟩
    simpa only [taggedGroup,groupKey,fastKey,carrier,h.2.1,h.2.2,quickDir_eq,Bool.false_eq_true,ite_false] using eq

#print axioms group_witness
end ConvexUnfolding.SectionK.ReliefPackets.Winding
