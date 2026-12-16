module
public import ConvexUnfolding.Nets.Tables.ReliefIndexWordsAll

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact corner checks through the indexed face, incidence and class tables
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

def indexedLabel (f k : Nat) := ConvexUnfolding.SectionI.HGT.corner (lk 64 CF (0,0,0) f) k
def indexedRank (a : Nat) := rankAt (sheetOf a) (indexedLabel (faceOf a) (cornerOf a))
def indexedReady (a : Nat) := validFace a && slotValid (sheetOf a) (indexedLabel (faceOf a) (cornerOf a))
def indexedCoverage (a : Nat) :=
  let r := indexedRank a
  let lo := quickStart r
  !(indexedReady a) || (List.range' lo (quickStart (r+1)-lo)).all fun i => checkedPair a (quickCorner i)
def indexedIndex (a : Nat) :=
  let ra := indexedRank a
  let lo := quickStart ra
  let hi := quickStart (ra+1)
  let pos := incidencePosition a
  let rr := indexedRep (quickDir a)
  !(validFace a) || (((decide (lo+pos<hi) && (quickCorner (lo+pos)==a)) &&
    decide (rr<37737 ∧ quickAngle a=quickAngle rr)) && validFace rr &&
    slotValid (sheetOf a) (indexedLabel (faceOf a) (cornerOf a)))
def indexedStamp (a : Nat) := !validFace a || (faceStamp a==indexedRank a*131072+indexedModel a)

theorem readIndex_eq (s bits i : Nat) (hs : s<3) :
    readIndex s bits i=packed (indexWords s) bits i := by
  change ((if i/32<indexSize s then indexWordAt s (i/32) else (indexWords s)[i/32]?.getD 0) >>>
      (i%32*bits))%(2^bits)=(((FastTable.ag (indexWords s) (i/32)).getD 0) >>> (i%32*bits))%(2^bits)
  rw [FastTable.ag_array]
  split
  · rename_i hw
    have size : indexSize s≤394 := by
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> decide
    have checked := List.all_eq_true.mp (reliefindexwords_valid (i/32) (by omega)) s (List.mem_range.mpr hs)
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
    rw [checked.resolve_left (by omega)]
  · rfl

theorem indexedModel_eq (v : Nat) : indexedModel v=modelCode v := by
  simp only [indexedModel,modelCode,readIndex_eq 0 7 _ (by decide),readIndex_eq 1 7 _ (by decide)] <;> rfl

theorem indexedRep_eq (q : Nat) : indexedRep q=dirRep q := readIndex_eq _ _ _ (by decide)

theorem indexedLabel_eq (f k : Nat) : indexedLabel f k=label f k :=
  congrArg (fun v => ConvexUnfolding.SectionI.HGT.corner v k) (lkF f)

theorem indexedRank_eq (a : Nat) : indexedRank a=rankOf a := by
  simp only [indexedRank,rankOf,indexedLabel_eq]

theorem indexedCoverage_eq (a : Nat) : indexedCoverage a=checkCoverage a := by
  simp only [indexedCoverage,checkCoverage,indexedReady,readyCorner,indexedLabel_eq,indexedRank_eq,
    quickStart_eq,quickCorner_eq,incidence,List.all_map,Function.comp_def]

theorem indexedIndex_eq (a : Nat) : indexedIndex a=quickIndex a := by
  simp only [indexedIndex,quickIndex,quickMembership,indexedRank_eq,indexedLabel_eq,indexedRep_eq]

theorem indexedStamp_eq (a : Nat) : indexedStamp a=stampTest a := by
  simp only [indexedStamp,stampTest,indexedRank_eq,indexedModel_eq]

theorem indexed_coverage_range (a n : Nat) (h : (List.range' a n).all indexedCoverage=true) :
    (List.range' a n).all checkCoverage=true := by
  rw [←funext indexedCoverage_eq]; exact h

theorem indexed_corner_range (a n : Nat) (h : (List.range' a n).all indexedIndex=true) :
    (List.range' a n).all quickIndex=true := by
  rw [←funext indexedIndex_eq]; exact h

theorem indexed_stamp_range (a n : Nat) (h : (List.range' a n).all indexedStamp=true) :
    (List.range' a n).all stampTest=true := by
  rw [←funext indexedStamp_eq]; exact h

#print axioms indexed_coverage_range
#print axioms indexed_corner_range
#print axioms indexed_stamp_range
end ConvexUnfolding.SectionK.ReliefPackets.Winding
