module
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexAll
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageAll
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksAll
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsAll
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalizedAxis
public import ConvexUnfolding.Nets.Tables.ReliefAngleSemantics
public import ConvexUnfolding.Nets.Tables.ReliefContactKeySound
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingAll
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingAll
public import ConvexUnfolding.Nets.Tables.ReliefContactEquivalent
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasRank
public import ConvexUnfolding.Nets.Tables.ReliefCaseBinding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every supported contact uses the same field as its checked representative
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.SectionI.Ext

theorem corner_index (a : Nat) (ha : a<37737) (hf : validFace a=true) :
    readyCorner a=true ∧ a∈incidence (rankOf a) ∧
    contactDirection a=canonicalAxis (dirOf a) ∧
    pointOf a=scaledPoint latticeDen (rankPoint (rankOf a)) := by
  let r := dirRep (dirOf a)
  have h := reliefvertexindex_valid a ha
  simp only [quickIndex,hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    quickDir_eq,quickAngle_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hr,eq⟩,vr⟩,slot⟩ := h
  have mem : a∈incidence (rankOf a) := by
    simp only [quickMembership,quickStart_eq,quickCorner_eq,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq] at hm
    apply List.mem_map.mpr
    exact ⟨packed vertexStart 16 (rankOf a)+incidencePosition a,
      List.mem_range'_1.mpr ⟨by omega,by omega⟩,hm.2⟩
  have hj : sheetOf a<7 := by unfold sheetOf; omega
  have hu := valid_rank ⟨sheetOf a,hj⟩ (label (faceOf a) (cornerOf a)) slot
  refine ⟨by simp only [readyCorner,hf,slot,Bool.true_and],mem,?_,
    congrArg (scaledPoint latticeDen) hu.2.symm⟩
  have norm (v : Nat) (hv : v<37737) (vf : validFace v=true) :
      contactDirection v=normalized (angleFrame (angleOf v)) := by
    obtain ⟨_,pos,ray⟩ := angle_edge_spec v hv vf
    have nz : multiplier v≠0 := by split at pos <;> grind
    unfold contactDirection
    rw [ray,normalized_scale _ _ nz]
  change contactDirection a=contactDirection r
  rw [norm _ ha hf,norm _ hr vr,eq]

private theorem valid_quotient (x y : Nat) (h : x/3=y/3) : validFace x=validFace y :=
  congrArg (fun n : Nat => decide ((n/1797=6 ∧ n%1797<561) ∨ (n/1797<6 ∧ 561≤n%1797 ∧ n%1797<1797))) h

theorem carrier_valid (a b : Nat) (first : Bool) (k : Nat) (hk : k<3)
    (ha : a<37737) (hb : b<37737) (va : validFace a=true) (vb : validFace b=true) :
    carrier a b first k<37737 ∧ validFace (carrier a b first k)=true := by
  let v := if first then a else b
  have hv : v<37737 := by unfold v; split <;> assumption
  have vv : validFace v=true := by unfold v; split <;> assumption
  have hdiv : (carrier a b first k)/3=v/3 := by unfold carrier; change (3*(v/3)+k)/3=v/3; omega
  exact ⟨by unfold carrier; change 3*(v/3)+k<37737; omega,
    (valid_quotient _ _ hdiv).trans vv⟩

private theorem angle_certified (x : Nat) (h : x<37737) (hv : validFace x=true) :
    EdgeAngle angleOf forwardPositive angleFrame lastAngle x := by
  obtain ⟨ha,hp,he⟩ := angle_edge_spec x h hv
  exact ⟨ha,multiplier x,he,hp⟩

private theorem prev_valid (a : Nat) (ha : a<37737) (v : validFace a=true) :
    previousRay a<37737 ∧ validFace (previousRay a)=true := by
  have h : previousRay a/3=a/3 := by unfold previousRay; omega
  exact ⟨by unfold previousRay; omega,(valid_quotient _ _ h).trans v⟩

private theorem support_inputs (a b : Nat) (first : Bool) (k c : Nat) (hk : k<3)
    (ha : a<37737) (hb : b<37737) (va : validFace a=true) (vb : validFace b=true)
    (pt : pointOf a=pointOf b) (hc : caseValid a b first k c 0=true) :
    fastCaseSupported a b first k=true ∧ horizontalFast a b (carrier a b first k)=false := by
  let e := carrier a b first k
  obtain ⟨ne,ve⟩ := carrier_valid a b first k hk ha hb va vb
  obtain ⟨nA,vA⟩ := prev_valid a ha va
  obtain ⟨nB,vB⟩ := prev_valid b hb vb
  have ref := fastCaseSupported_iff a b first k hk frame_positive_iff
    (angle_certified e ne ve) (angle_certified a ha va) (angle_certified _ nA vA)
    (angle_certified b hb vb) (angle_certified _ nB vB) pt
  have raw := hc
  simp only [caseValid,Bool.and_eq_true,Bool.not_eq_true'] at raw
  refine ⟨ref.mpr raw.1.2,?_⟩
  cases hg : horizontalFast a b e with
  | false => rfl
  | true =>
    simp only [horizontalFast,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
    obtain ⟨⟨⟨ah,bh⟩,wh⟩,code⟩ := hg
    have ye : (caseAxis a b first k).2=0 := by
      rw [←carrier_raw_ray a b first k hk]
      change (edgeDirection e (cornerOf e)).2=0
      rw [(angle_edge_spec e ne ve).2.2,code,show angleFrame 4413=(1,0) by decide +kernel]
      simp only [scale2,Rat.mul_zero]
    have yes : horizontalSource a b (caseAxis a b first k)=true := by
      simp only [horizontalSource,ah,bh,wh,ye,beq_self_eq_true,decide_true,Bool.and_true]
    exact False.elim (Bool.false_ne_true (raw.2 ▸ yes))

theorem case_representation (a b : Nat) (first : Bool) (k c : Nat) (hk : k<3)
    (hc : c=1 ∨ c=2) (ha : a<37737) (hb : b<37737) (va : validFace a=true) (vb : validFace b=true)
    (hr : rankOf a=rankOf b) (hcase : caseValid a b first k c 0=true) :
    ∃ i, i<caseCount ∧ sheetOf a=sheetOf (entryA i) ∧ sheetOf b=sheetOf (entryB i) ∧
      ∀ n, recordValue (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) 0 (pointOf a)
        (normalized (caseAxis a b first k)) n=contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) n := by
  let e := carrier a b first k
  obtain ⟨ra,_,_,pa⟩ := corner_index a ha va
  have mb := (corner_index b hb vb).2.1
  rw [←hr] at mb
  have pb := (corner_index b hb vb).2.2.2
  have pt : pointOf a=pointOf b := pa.trans ((congrArg (fun z => scaledPoint latticeDen (rankPoint z)) hr).trans pb.symm)
  obtain ⟨fs,fz⟩ := support_inputs a b first k c hk ha hb va vb pt hcase
  obtain ⟨i,hi,key⟩ := covered_of_checks reliefgroupchecks_valid a b first k c ra hc hk mb hcase fs fz (reliefcasecoverage_valid a ha)
  change fastKey a b e c=wordTag i at key
  have ent := reliefentrybounds_valid i (show i<32174 from hi)
  simp only [entryShape,Bool.and_eq_true,decide_eq_true_eq] at ent
  have sheets (x : Nat) (hx : x<37737) : sheetOf x<7 := by unfold sheetOf; omega
  have stamp (x : Nat) (hx : x<37737) (v : validFace x=true) : faceStamp x=rankOf x*131072+modelCode x := by
    have hh := reliefstampbinding_valid x hx
    simpa only [stampTest,v,Bool.not_true,Bool.false_or,beq_iff_eq] using hh
  have htag := relieftagbinding_valid i (show i<32174 from hi)
  simp only [quickTagTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,quickKey_eq] at htag
  have hA := sheets _ ent.1.1.1.1
  have hB := sheets _ ent.1.1.1.2.1
  have tag := htag.1.trans (fastKey_actual _ _ _ _ hA hB
    (stamp _ ent.1.1.1.1 ent.1.1.2) (stamp _ ent.1.1.1.2.1 ent.1.2))
  have certified := (keyShape_iff a b e c i hi (by omega) htag.2 (sheets a ha) (sheets b hb)
    hA hB (stamp a ha va) (stamp b hb vb) tag).mp key
  have h := certified
  simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq] at h
  have qA := corner_index (entryA i) ent.1.1.1.1 ent.1.1.2
  have qE := corner_index (entryE i) ent.1.1.1.2.2 ent.2
  obtain ⟨ne,ve⟩ := carrier_valid a b first k hk ha hb va vb
  have eq := (record_equiv_of_rank a b e c i certified pa qA.2.2.2 (corner_index e ne ve).2.2.1 qE.2.2.1).2
  exact ⟨i,hi,h.1.2.1,h.2.1,fun n => by simpa only [contactRecordValue,e,carrier_direction a b first k hk] using eq n⟩

#print axioms case_representation
end ConvexUnfolding.SectionK.ReliefPackets.Winding
