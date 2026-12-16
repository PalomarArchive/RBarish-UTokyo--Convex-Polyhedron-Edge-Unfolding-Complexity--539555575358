module
public import ConvexUnfolding.Nets.Tables.ReliefContactKeyDecode
public import ConvexUnfolding.Nets.Tables.ReliefContactKeyWords
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The packed rank and shape comparison certifies the actual contact representative
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem fastKey_actual (a b e c : Nat) (ha : sheetOf a<7) (hb : sheetOf b<7)
    (hsa : faceStamp a=rankOf a*131072+modelCode a) (hsb : faceStamp b=rankOf b*131072+modelCode b) :
    fastKey a b e c=candidateKey a b e c := by
  have ba := modelCode_lt a ha
  have bb := modelCode_lt b hb
  have ra : faceStamp a/131072=rankOf a := by omega
  have ma : faceStamp a%131072=modelCode a := by omega
  have mb : faceStamp b%131072=modelCode b := by omega
  simp only [fastKey,candidateKey,ra,ma,mb]

theorem keyShape_iff (a b e c i : Nat) (hi : i<caseCount) (hc : c<4) (hC : entryC i<4)
    (ha : sheetOf a<7) (hb : sheetOf b<7) (hA : sheetOf (entryA i)<7) (hB : sheetOf (entryB i)<7)
    (hsa : faceStamp a=rankOf a*131072+modelCode a) (hsb : faceStamp b=rankOf b*131072+modelCode b)
    (hwt : wordTag i=candidateKey (entryA i) (entryB i) (entryE i) (entryC i)) :
    fastKey a b e c=wordTag i ↔ equivalent a b e c i=true := by
  rw [fastKey_actual _ _ _ _ ha hb hsa hsb,hwt]
  constructor
  · exact candidateKey_equivalent _ _ _ _ _ hi hc hC ha hb hA hB
  · intro he
    simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨_,ec,er,ed⟩,sa,pa,ga⟩,sb,pb,gb⟩ := he
    simp only [candidateKey,modelCode,ec,er,ed,sa,pa,ga,sb,pb,gb]

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.keyShape_iff
