module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagTable
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
public import ConvexUnfolding.Nets.Tables.ReliefEntryRowSpec
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache

def faceTagValid (i : Nat) : Bool :=
  let c := faceCorner i
  let j := sheetOf c
  let p := facePoint i
  let t := faceTag i
  let m := neededMask j j
  decide (t%65536=c ∧ t/65536%4=faceRoot i ∧ t/262144=p ∧
    j<7 ∧ p<pointCount ∧ m &&& validMask p=m)

private theorem term_on_either (j k n : Nat) (h : n∈termsOn j k) :
    n∈termsOn j j ∨ n∈termsOn k k := by
  simp only [termsOn,List.mem_filter,decide_eq_true_eq] at *
  grind

private theorem own_mask (a n : Nat) (h : faceTagValid a=true)
    (hn : n∈termsOn (sheetOf (faceCorner a)) (sheetOf (faceCorner a))) :
    (validMask (facePoint a)).testBit n=true := by
  obtain ⟨_,_,_,hj,_,hm⟩ := of_decide_eq_true h
  have bit := needed_mask _ _ _ hj hj hn
  have eqv := congrArg (fun t : Nat => t.testBit n) hm
  simpa only [Nat.testBit_and,bit,Bool.true_and] using eqv

private theorem row_fields (i u v e : Nat) (ea : e<65536)
    (h : entry i=u%65536+v%65536*65536+e*4294967296+(u/65536%4)*281474976710656) :
    entryA i=u%65536 ∧ entryB i=v%65536 ∧ entryE i=e ∧ entryC i=u/65536%4 := by
  simp only [entryA,entryB,entryC,entryE,Nat.shiftRight_eq_div_pow,h]
  omega

theorem slots_of_tag (i : Nat) (h : recordTagMatches i=true)
    (valid : ∀ a, a<faceCount → faceTagValid a=true) : checkSlots i=true := by
  obtain ⟨ha,hb,he,hr,hp,hz⟩ := of_decide_eq_true h
  have va := valid _ ha
  have vb := valid _ hb
  obtain ⟨ac,ar,ap,_,rr,_⟩ := of_decide_eq_true va
  obtain ⟨bc,br,bp,_,_,_⟩ := of_decide_eq_true vb
  have lim : angleCorner (slotE i)<65536 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b,e,c⟩ := row_fields _ _ _ _ lim hz
  have atA := ac.symm.trans a.symm
  have atB := bc.symm.trans b.symm
  have same := ap.symm.trans (hp.trans bp)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨ha,hb,he,atA,ar.symm.trans c.symm,atB,br.symm.trans hr,same,e.symm⟩,
    List.all_eq_true.mpr ?_⟩
  intro n hn
  have limN : n<29 := List.mem_range.mp (List.mem_filter.mp hn).1
  change n∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)) at hn
  rw [←atA,←atB] at hn
  have bit : (validMask (facePoint (slotA i))).testBit n=true := by
    rcases term_on_either _ _ _ hn with t|t
    · exact own_mask _ _ va t
    · rw [same]
      exact own_mask _ _ vb t
  have ok := List.all_eq_true.mp (point_mask _ rr) n (List.mem_range.mpr limN)
  simp only [bit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  apply decide_eq_true
  exact ok

#print axioms slots_of_tag
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
